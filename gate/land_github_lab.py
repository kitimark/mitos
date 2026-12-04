import argparse
import json
import os
import sys
import tempfile
from dataclasses import asdict, dataclass, replace
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from land_github_api import CANARY, LAB_REPO, OWNER_ID, Lab, Refused, request
from land_github_checks import GATE, read_checks
from land_github_events import receive
from land_github_replay import check_remote_fixture, prepare_replay, publish_replay
from land_github_rules import verify_rules
from land_github_veto import Held, check_command
from land_local_git import GitError, valid_commit_id
from land_worker import Checks, positive_id


CASES = ("replay", "green", "missing", "failed", "retarget", "moved-base", "held", "lost-response")


class Uncertain(Refused):
    pass


class Pending(Refused):
    pass


@dataclass(frozen=True)
class Trial:
    repo_id: int
    run_id: int
    case: str
    pr: int
    comment: int
    activated_at: str
    ref: str
    head: str
    base: str


def trusted_run(lab):
    env = os.environ
    if (env.get("GITHUB_ACTIONS") != "true" or env.get("GITHUB_EVENT_NAME") not in ("workflow_dispatch", "issue_comment")
            or env.get("GITHUB_REPOSITORY") != LAB_REPO or env.get("GITHUB_REPOSITORY_ID") != str(lab.id)
            or env.get("GITHUB_ACTOR_ID") != str(OWNER_ID) or env.get("GITHUB_RUN_ATTEMPT") != "1"
            or env.get("GITHUB_REF") != "refs/heads/main"
            or env.get("GITHUB_WORKFLOW_REF") != f"{LAB_REPO}/.github/workflows/land-exercise.yml@refs/heads/main"):
        raise Refused("lab writes require an original owner event on the trusted main workflow")
    run = int(env["GITHUB_RUN_ID"])
    if not positive_id(run):
        raise Refused("invalid lab exercise run")
    return run


def triggered(case, pr, comment):
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    if os.environ["GITHUB_EVENT_NAME"] == "issue_comment":
        receipt = receive(os.environ, event)
        if (not receipt or receipt["command"] != "/land" or case != "replay"
                or (receipt["pull_number"], receipt["comment_id"]) != (pr, comment)
                or str(pr) != os.environ.get("LAND_NATIVE_PR")):
            raise Refused("expected a fresh original native /land on the prearmed lab PR")
        return
    inputs = event["inputs"]
    if (inputs["case"], str(inputs["pr"]), str(inputs["comment"])) != (case, str(pr), str(comment)):
        raise Refused("trial differs from the original owner dispatch inputs")


def ready(lab, pull, case):
    if case == "missing":
        checks = lab.get(f"commits/{pull.head}/check-runs?check_name={GATE}&filter=all&per_page=1")
        if type(checks["total_count"]) is not int or checks["total_count"] != 0 or checks["check_runs"] != []:
            raise Refused("the missing-check trial requires an absent gate")
    else:
        c = read_checks(lab, pull)
        expected = "failure" if case == "failed" else "success"
        if ((c.pr, c.base, c.head, c.checkout, c.result) !=
                (pull.pr, pull.base, pull.head, pull.head, expected)):
            raise Refused(f"the trial requires exact candidate CI with result {expected}")


def arm(lab, case, pr, comment, activated_at):
    run = trusted_run(lab)
    triggered(case, pr, comment)
    if case not in CASES:
        raise Refused("unknown exercise")
    pull = lab.pull(pr)
    check_command(lab, pr, comment, activated_at)
    check_remote_fixture(lab, pull, case, on_base=case != "replay")
    if case != "replay":
        ready(lab, pull, case)
    trial = Trial(lab.id, run, case, pr, comment, activated_at, pull.ref, pull.head, pull.base)
    native_fixture(trial)
    return trial


def native_fixture(trial):
    if (os.environ["GITHUB_EVENT_NAME"] == "issue_comment"
            and (trial.head, trial.base) != (os.environ.get("LAND_NATIVE_HEAD"), os.environ.get("LAND_NATIVE_BASE"))):
        raise Refused("observed source or base differs from the prearmed native lab fixture")


def bind(lab, trial):
    triggered(trial.case, trial.pr, trial.comment)
    native_fixture(trial)
    if (trusted_run(lab) != trial.run_id or lab.id != trial.repo_id or trial.case not in CASES
            or not positive_id(trial.pr) or not positive_id(trial.comment)
            or not valid_commit_id(trial.head) or not valid_commit_id(trial.base)
            or trial.activated_at != os.environ["LAND_ACTIVATED_AT"]):
        raise Refused("the armed trial no longer matches this run or activation")


def replay_source(lab, trial):
    bind(lab, trial)
    lab.installation()
    if trial.case != "replay":
        raise Refused("expected a source replay trial")
    with tempfile.TemporaryDirectory() as directory:
        plan = prepare_replay(lab, trial.pr, directory)
        if (plan.ref, plan.head, plan.base) != (trial.ref, trial.head, trial.base):
            raise Refused("the armed source or base changed")
        check_command(lab, trial.pr, trial.comment, trial.activated_at)
        changed = publish_replay(lab, plan)
        return {"result": "source updated" if changed else "already current",
                "before": plan.head, "candidate": plan.candidate, "prepared_on": plan.base}


def consume(lab, trial):
    marker = f"refs/tags/land-lab-attempt/{trial.pr}"
    try:
        status, body = request("POST", f"repos/{lab.repo}/git/refs", {"ref": marker, "sha": trial.head})
    except Refused as error:
        raise Uncertain(f"{marker}: attempt marker outcome unknown; do not retry") from error
    if (status != 201 or not isinstance(body, dict) or body.get("ref") != marker
            or not isinstance(body.get("object"), dict) or body["object"].get("type") != "commit"
            or body["object"].get("sha") != trial.head):
        raise Uncertain(f"attempt marker {marker} was not confirmed fresh (HTTP {status}); stop and inspect it")
    return marker


def target_for_submission(lab, trial):
    target = CANARY if trial.case == "retarget" else "main"
    p = lab.pull(trial.pr, target)
    if (p.ref, p.head) != (trial.ref, trial.head):
        raise Refused("source changed after arming")
    if trial.case == "moved-base":
        if p.base == trial.base:
            raise Refused("the lab main has not advanced since arming")
        change = lab.get(f"compare/{trial.base}...{p.base}?per_page=1")
        stale = lab.get(f"compare/{p.base}...{p.head}?per_page=1")
        if (change["status"] != "ahead" or change["merge_base_commit"]["sha"] != trial.base
                or stale["status"] != "diverged" or stale["merge_base_commit"]["sha"] == p.base):
            raise Refused("the moved-base trial requires a genuinely stale candidate")
    elif p.base != trial.base or (target == CANARY and lab.tip("main") != trial.base):
        raise Refused("the lab base changed or the protected canary did not start at the armed main")
    elif target == "main":
        ready(lab, p, trial.case)
    return p


def transition(lab, trial):
    bind(lab, trial)
    if trial.case == "held":
        try:
            check_command(lab, trial.pr, trial.comment, trial.activated_at)
        except Held:
            return {"result": "withdrawn", "merge_requests": 0}
        raise Refused("waiting for a native owner /hold after arming")
    if trial.case not in ("retarget", "moved-base"):
        raise Refused("no operator transition for this case")
    return asdict(target_for_submission(lab, trial))


def policy_refusal(case, status, body):
    if status not in (403, 405, 409, 422) or not isinstance(body, dict):
        return False
    message = str(body.get("message", "")).lower()
    reasons = {
        "retarget": ("changes to this branch are restricted", "restricted from updating", "cannot update this protected ref"),
        "moved-base": ("out of date", "out-of-date", "not up to date", "behind the base"),
        "missing": ("required status check", "required check"),
        "failed": ("required status check", "required check"),
    }
    return any(reason in message for reason in reasons[case])


def rebased_trees(lab, base, head):
    span = lab.get(f"compare/{base}...{head}?per_page=100")
    rows = span["commits"]
    if (span["status"] != "ahead" or span["merge_base_commit"]["sha"] != base
            or not 0 < len(rows) <= 100 or span["total_commits"] != len(rows)):
        raise Uncertain("incomplete merged commit range")
    trees = []
    parent = base
    for row in rows:
        tree = row["commit"]["tree"]["sha"]
        if (not valid_commit_id(row["sha"]) or not valid_commit_id(tree)
                or [p["sha"] for p in row["parents"]] != [parent]):
            raise Uncertain("merged history is not a linear replay on the armed base")
        parent = row["sha"]
        trees.append(tree)
    if parent != head:
        raise Uncertain("merged range does not end at the reported head")
    return trees


def await_replay(lab, trial, published):
    bind(lab, trial)
    if (trial.case != "replay" or not isinstance(published, dict)
            or (published.get("before"), published.get("prepared_on")) != (trial.head, trial.base)
            or not valid_commit_id(published.get("candidate"))):
        raise Refused("source job did not identify the armed replay")
    candidate = published["candidate"]
    if published.get("result") != ("already current" if candidate == trial.head else "source updated"):
        raise Refused("unconfirmed source publication")
    p = lab.pull(trial.pr)
    if (p.ref, p.head, p.base) != (trial.ref, candidate, trial.base):
        raise Refused("source or base changed after the replay")
    check_command(lab, trial.pr, trial.comment, trial.activated_at)
    checks = read_checks(lab, p)
    if checks.result == "pending":
        raise Pending("waiting for CI on the published candidate")
    if checks != Checks(trial.pr, trial.base, candidate, candidate, "success"):
        raise Refused("published candidate did not pass its exact gate")
    return replace(trial, head=candidate)


def submit(lab, trial, published=None):
    if trial.case == "replay":
        trial = await_replay(lab, trial, published)
    else:
        bind(lab, trial)
    lab.installation()
    if trial.case == "held":
        return transition(lab, trial)
    check_command(lab, trial.pr, trial.comment, trial.activated_at)
    before = target_for_submission(lab, trial)
    check_remote_fixture(lab, before, trial.case, on_base=trial.case != "moved-base")
    marker = consume(lab, trial)
    if target_for_submission(lab, trial) != before:
        raise Refused("lab PR changed after marking this attempt")
    check_command(lab, trial.pr, trial.comment, trial.activated_at)
    try:
        status, body = request("PUT", f"repos/{lab.repo}/pulls/{trial.pr}/merge",
                               {"sha": trial.head, "merge_method": "rebase"})
    except Refused as error:
        raise Uncertain(f"{marker}: merge outcome unknown; do not retry") from error
    if trial.case == "lost-response":
        raise Uncertain(f"{marker}: merge response deliberately discarded; do not retry")
    if trial.case in ("retarget", "moved-base", "missing", "failed"):
        if status == 200:
            raise Refused(f"{marker}: unexpected provider acceptance; inspect the lab and stop")
        if not policy_refusal(trial.case, status, body):
            raise Uncertain(f"{marker}: unclassified provider response HTTP {status}; do not retry")
        target = CANARY if trial.case == "retarget" else "main"
        if lab.pull(trial.pr, target) != before or (target == CANARY and lab.tip("main") != trial.base):
            raise Refused("could not confirm unchanged lab refs after the refusal")
        return {"result": "provider refused", "case": trial.case, "status": status, "marker": marker,
                "message": body.get("message") if isinstance(body, dict) else None,
                "target": target, "base": before.base, "head": before.head}
    if status != 200 or not isinstance(body, dict) or body.get("merged") is not True or not valid_commit_id(body.get("sha")):
        raise Uncertain(f"{marker}: merge did not return a positive receipt (HTTP {status}); do not retry")
    try:
        confirm_merge(lab, trial, body["sha"])
    except (Refused, KeyError, TypeError, ValueError) as error:
        raise Uncertain(f"{marker}: could not confirm merged history and refs; do not retry") from error
    return {"result": "merged", "pr": trial.pr, "head": trial.head, "previous_main": trial.base,
            "new_main": body["sha"], "marker": marker}


def confirm_merge(lab, trial, merged):
    receipt = lab.get(f"pulls/{trial.pr}")
    if (receipt["number"] != trial.pr or receipt["merged"] is not True or receipt["base"]["ref"] != "main"
            or receipt["base"]["repo"]["id"] != lab.id or receipt["head"]["repo"]["id"] != lab.id
            or receipt["head"]["sha"] != trial.head or receipt["merge_commit_sha"] != merged
            or lab.tip("main") != merged
            or rebased_trees(lab, trial.base, trial.head) != rebased_trees(lab, trial.base, merged)):
        raise Refused("merge response and lab refs disagree")


def observe(lab, path):
    receipt = json.loads(path.read_bytes())
    if ((receipt["repository_id"], receipt["repository"], receipt["owner_id"]) != (lab.id, lab.repo, OWNER_ID)
            or receipt["source_head"] is not None or not positive_id(receipt["pull_number"])):
        raise Refused("command receipt does not identify this lab")
    if receipt["command"] == "/hold":
        return {"result": "withdrawal received", "comment_id": receipt["comment_id"]}
    if receipt["command"] != "/land":
        raise Refused("expected an original owner command")
    with tempfile.TemporaryDirectory() as directory:
        plan = prepare_replay(lab, receipt["pull_number"], directory)
        return {"result": "replay prepared locally", "comment_id": receipt["comment_id"],
                "observed_head": plan.head, "observed_main": plan.base, "candidate": plan.candidate,
                "head_at_creation": None}


def main():
    parser = argparse.ArgumentParser(description="Private GitHub provider acceptance exercise")
    commands = parser.add_subparsers(dest="action", required=True)
    commands.add_parser("audit")
    commands.add_parser("observe").add_argument("--receipt", required=True, type=Path)
    start = commands.add_parser("arm")
    start.add_argument("case", choices=CASES)
    start.add_argument("pr", type=int)
    start.add_argument("comment", type=int)
    commands.add_parser("publish")
    commands.add_parser("submit")
    commands.add_parser("transition")
    commands.add_parser("await-replay")
    commands.add_parser("arm-native")
    args = parser.parse_args()
    try:
        lab = Lab.open(int(os.environ["LAND_REPOSITORY_ID"]))
        if args.action == "audit":
            trusted_run(lab)
            result = verify_rules(lab, int(os.environ["LAND_SOURCE_APP_ID"]), int(os.environ["LAND_MERGE_APP_ID"]))
        elif args.action == "observe":
            result = observe(lab, args.receipt)
        elif args.action == "arm":
            result = asdict(arm(lab, args.case, args.pr, args.comment, os.environ["LAND_ACTIVATED_AT"]))
        elif args.action == "arm-native":
            event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
            if os.environ["GITHUB_EVENT_NAME"] != "issue_comment":
                raise Refused("expected an original lab issue comment")
            result = asdict(arm(lab, "replay", event["issue"]["number"], event["comment"]["id"],
                                os.environ["LAND_ACTIVATED_AT"]))
        else:
            trial = Trial(**json.loads(os.environ["LAND_ARMED_TRIAL"]))
            if args.action in ("await-replay", "submit") and trial.case == "replay":
                published = json.loads(os.environ["LAND_PUBLISHED_REPLAY"])
                result = (asdict(await_replay(lab, trial, published)) if args.action == "await-replay"
                          else submit(lab, trial, published))
            else:
                run = {"publish": replay_source, "submit": submit, "transition": transition}
                result = run[args.action](lab, trial)
        print(json.dumps(result, sort_keys=True, separators=(",", ":")))
    except Pending as error:
        parser.exit(75, f"{error}\n")
    except (KeyError, OSError, TypeError, ValueError, Refused, GitError) as error:
        parser.exit(1, f"Land lab stopped: {error}\n")


if __name__ == "__main__":
    main()
