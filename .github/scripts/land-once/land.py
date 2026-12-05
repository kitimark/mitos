import http.client
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "gate"))
from land_local_git import LocalGit, git, valid_commit_id

REPO = "kitimark/mitos"
REPO_ID = 1448527965
OWNER_ID = 31288625
SOURCE = "land-smoke/native-once"
MARKER = "labs/land-native/positive.txt"
PAYLOAD = "Land native one-shot\n"
API = f"https://api.github.com/repos/{REPO}"
WEB = f"https://github.com/{REPO}"
WORKFLOW = "land-one-shot.yml"


class Stop(RuntimeError):
    pass


def require(ok, message):
    if not ok:
        raise Stop(message)


def positive(n):
    return type(n) is int and n > 0


def timestamp(s):
    return datetime.strptime(s, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)


def owner(user):
    return (user["id"], user["type"], user["login"]) == (OWNER_ID, "User", "kitimark")


@dataclass(frozen=True)
class Arm:
    pr: int
    head: str
    base: str
    after: str
    comment: int
    run: int


def authorization(env, event):
    pins = json.loads(env["LAND_ONE_SHOT"])
    pr, head, base, after = (pins[k] for k in ("pr", "head", "base", "after"))
    require(positive(pr) and valid_commit_id(head) and valid_commit_id(base) and head != base, "invalid arm pins")
    repo, issue, comment = event["repository"], event["issue"], event["comment"]
    require(env["GITHUB_REPOSITORY"] == repo["full_name"] == REPO and repo["id"] == REPO_ID
            and owner(repo["owner"]) and env["GITHUB_EVENT_NAME"] == "issue_comment" and event["action"] == "created"
            and env["GITHUB_REF"] == "refs/heads/main" and env["GITHUB_SHA"] == base
            and env["GITHUB_RUN_ATTEMPT"] == "1" and env["GITHUB_ACTOR_ID"] == str(OWNER_ID)
            and env["GITHUB_ACTOR"] == "kitimark" and owner(event["sender"]), "unexpected workflow invocation")
    require(issue["number"] == pr and issue["pull_request"]["url"] == f"{API}/pulls/{pr}"
            and positive(comment["id"]) and owner(comment["user"]) and comment["body"] == "/land"
            and comment.get("performed_via_github_app") is None and comment["created_at"] == comment["updated_at"]
            and timestamp(after) < timestamp(comment["created_at"]) <= datetime.now(timezone.utc),
            "expected a fresh original owner /land on the armed PR")
    run = int(env["GITHUB_RUN_ID"])
    require(positive(run), "invalid run ID")
    return Arm(pr, head, base, after, comment["id"], run)


def get(path):
    result = subprocess.run(["gh", "api", "--hostname", "github.com", "--method", "GET", "--include",
                             "-H", "Cache-Control: no-cache", "-H", "X-GitHub-Api-Version: 2026-03-10", f"repos/{REPO}/{path}"],
                            env={"PATH": os.environ["PATH"], "GH_TOKEN": os.environ["GH_TOKEN"]},
                            capture_output=True, text=True, timeout=30)
    headers, separator, body = result.stdout.partition("\n\n")
    require(result.returncode == 0 and separator and headers.splitlines()[0].split()[1] == "200"
            and 'rel="next"' not in headers.lower(), f"failed or incomplete GitHub GET: {path.split('?')[0]}")
    return json.loads(body)


def inventory(page, field):
    rows = page[field]
    require(isinstance(rows, list) and type(page["total_count"]) is int and page["total_count"] == len(rows) <= 100,
            f"incomplete {field}")
    ids = [r["id"] for r in rows]
    require(all(positive(n) for n in ids) and len(set(ids)) == len(rows), f"ambiguous {field}")
    return rows


def command(arm):
    require(datetime.now(timezone.utc) < timestamp(arm.after) + timedelta(hours=1), "arm expired")
    runs = inventory(get(f"actions/workflows/{WORKFLOW}/runs?event=issue_comment&head_sha={arm.base}"
                         f"&created=%3E%3D{arm.after}&per_page=100"), "workflow_runs")
    claims = [r for r in runs if r["display_title"] == f"Land one-shot PR {arm.pr} /land"]
    require(len(claims) == 1 and claims[0]["id"] == arm.run and claims[0]["run_attempt"] == 1,
            "this must be the sole original Land run for this arm")
    rows = get(f"issues/{arm.pr}/comments?since={arm.after}&per_page=100")
    require(isinstance(rows, list) and len(rows) <= 100, "incomplete comment read")
    lands = []
    for row in rows:
        if timestamp(row["created_at"]) <= timestamp(arm.after):
            continue
        require(positive(row["user"]["id"]), "unknown fresh author")
        if row["user"]["id"] != OWNER_ID:
            continue
        require(owner(row["user"]) and row["issue_url"] == f"{API}/issues/{arm.pr}", "unattributed owner comment")
        if row["performed_via_github_app"] is not None:
            require(positive(row["performed_via_github_app"]["id"]), "unknown posting app")
            continue
        require(isinstance(row["body"], str) and row["updated_at"] == row["created_at"], "owner comment edited or unreadable")
        require(row["body"] != "/hold", "withdrawn by owner /hold")
        if row["body"] == "/land":
            lands.append(row["id"])
    require(lands == [arm.comment], "original native command missing, superseded or duplicated")


def expect_ref(ref, oid):
    actual = get(f"git/ref/heads/{ref}")
    require(actual["ref"] == f"refs/heads/{ref}" and actual["object"]["type"] == "commit"
            and actual["object"]["sha"] == oid, "armed branch moved")


def current(arm, head, previous=None):
    expect_ref("main", arm.base)
    expect_ref(SOURCE, head)
    pr = get(f"pulls/{arm.pr}")
    require(pr["number"] == arm.pr and pr["state"] == "open" and pr["draft"] is False
            and pr["title"] == "Land native smoke" and pr["body"] in (None, "")
            and pr["base"]["ref"] == "main" and pr["head"]["ref"] == SOURCE and pr["base"]["sha"] == arm.base
            and all(pr[s]["repo"]["id"] == REPO_ID and pr[s]["repo"]["full_name"] == REPO for s in ("base", "head")),
            "PR no longer matches the arm")
    if previous is not None and pr["head"]["sha"] == previous != head:
        return None
    require(pr["head"]["sha"] == head, "PR head changed")
    return pr


def protection():
    checks = [r["parameters"] for r in get("rules/branches/main") if r["type"] == "required_status_checks"]
    require(len(checks) == 1 and checks[0]["strict_required_status_checks_policy"] is True
            and checks[0]["required_status_checks"] == [{"context": "gate", "integration_id": 15368}],
            "strict main gate requirement changed")


def fixture(local, parent, tip):
    d = local.git_dir
    require(git(d, "rev-list", "--parents", "-1", tip) == f"{tip} {parent}", "expected one linear fixture commit")
    require(git(d, "show", "-s", "--format=%B", tip) == "Land native smoke", "unexpected fixture commit message")
    blob = git(d, "hash-object", "--stdin", input_text=PAYLOAD)
    diff = git(d, "diff-tree", "-r", "--no-commit-id", "--no-renames", "--raw", "--no-abbrev", parent, tip)
    require(diff == f":000000 100644 {'0' * 40} {blob} A\t{MARKER}", "expected only the literal fixture addition")
    return git(d, "rev-parse", f"{tip}^{{tree}}")


def network_git(local, *args):
    env = {"PATH": os.environ["PATH"], "GH_TOKEN": os.environ["GH_TOKEN"], "GIT_CONFIG_NOSYSTEM": "1",
           "GIT_CONFIG_GLOBAL": os.devnull, "GIT_TERMINAL_PROMPT": "0", "GIT_ALLOW_PROTOCOL": "https"}
    return subprocess.run(["git", local.git_dir, "-c", "core.hooksPath=/dev/null", "-c", "http.followRedirects=false",
                           "-c", "credential.helper=", "-c", "credential.helper=!gh auth git-credential", *args],
                          env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, text=True, check=True, timeout=120).stdout


def fetch(local):
    network_git(local, "fetch", "--no-tags", "--no-recurse-submodules", WEB + ".git",
                "refs/heads/main:refs/heads/main", f"refs/heads/{SOURCE}:refs/heads/{SOURCE}")


def publish(local, arm, candidate):
    ref = f"refs/heads/{SOURCE}"
    refspec = f"{candidate}:{ref}"
    output = network_git(local, "push", "--porcelain", "--no-follow-tags", f"--force-with-lease={ref}:{arm.head}",
                         WEB + ".git", refspec)
    rows = [line.split("\t") for line in output.splitlines() if "\t" in line]
    require(len(rows) == 1 and len(rows[0]) == 3 and rows[0][:2] == ["+", refspec],
            "Git did not report a forced update to the armed source")
    expect_ref(SOURCE, candidate)
    print(f"Published {ref} from {arm.head} to {candidate} on base {arm.base}", flush=True)


def green(arm, head):
    runs = inventory(get(f"actions/workflows/ci.yml/runs?event=pull_request&head_sha={head}&per_page=100"), "workflow_runs")
    if not runs:
        return False
    numbers = [r["run_number"] for r in runs]
    require(all(positive(n) for n in numbers) and len(set(numbers)) == len(runs), "ambiguous CI run order")
    run = max(runs, key=lambda r: r["run_number"])
    require(positive(run["run_attempt"]) and positive(run["check_suite_id"]) and run["path"] == ".github/workflows/ci.yml"
            and run["event"] == "pull_request" and run["repository"]["id"] == run["head_repository"]["id"] == REPO_ID
            and run["head_sha"] == head and run["head_branch"] == SOURCE, "wrong CI workflow or head")
    if run["status"] != "completed" or run["conclusion"] == "action_required":
        return False
    require(run["conclusion"] == "success", "latest CI failed")
    pr, = run["pull_requests"]
    require(pr["number"] == arm.pr and pr["head"]["sha"] == head and pr["base"]["sha"] == arm.base
            and pr["head"]["ref"] == SOURCE and pr["base"]["ref"] == "main"
            and all(pr[s]["repo"]["id"] == REPO_ID for s in ("base", "head")), "wrong CI pull request")
    jobs = inventory(get(f"actions/runs/{run['id']}/attempts/{run['run_attempt']}/jobs?per_page=100"), "jobs")

    def successful_job(name):
        matches = [j for j in jobs if j["name"] == name]
        require(len(matches) == 1, f"expected one {name} job")
        job = matches[0]
        url = f"{WEB}/actions/runs/{run['id']}/job/{job['id']}"
        require(job["run_id"] == run["id"] and job["run_attempt"] == run["run_attempt"] and job["head_sha"] == head
                and job["html_url"] == url and job["status"] == "completed" and job["conclusion"] == "success",
                f"{name} did not succeed on this head and attempt")
        return job

    successful_job("prove")
    job = successful_job("gate")
    match = re.fullmatch(re.escape(API + "/check-runs/") + r"([1-9][0-9]*)", job["check_run_url"])
    require(match, "invalid gate check URL")
    check = get(f"check-runs/{match[1]}")
    require(positive(check["id"]) and str(check["id"]) == match[1] and check["url"] == job["check_run_url"]
            and check["app"]["id"] == 15368 and check["check_suite"]["id"] == run["check_suite_id"]
            and check["name"] == "gate" and check["head_sha"] == head and check["details_url"] == job["html_url"]
            and check["status"] == "completed" and check["conclusion"] == "success", "wrong required check")
    return True


def tested_tree(pr, arm, head, tree):
    oid = pr["merge_commit_sha"]
    if oid is None or pr["mergeable"] is None:
        return False
    require(pr["mergeable"] is True and valid_commit_id(oid), "PR cannot merge cleanly")
    obj = get(f"git/commits/{oid}")
    parents = [arm.base] if oid == head else [arm.base, head]
    return (obj["sha"] == oid and [p["sha"] for p in obj["parents"]] == parents
            and obj["tree"]["sha"] == tree)


def submit(arm, head):
    conn = http.client.HTTPSConnection("api.github.com", timeout=30)
    try:
        conn.request("PUT", f"/repos/{REPO}/pulls/{arm.pr}/merge",
                     body=json.dumps({"sha": head, "merge_method": "rebase"}),
                     headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"], "User-Agent": "mitos-land-one-shot",
                              "Content-Type": "application/json", "Accept": "application/vnd.github+json",
                              "X-GitHub-Api-Version": "2026-03-10"})
        reply = conn.getresponse()
        require(reply.status == 200, f"merge returned HTTP {reply.status}. Inspect the PR before any further action")
        receipt = json.loads(reply.read())
        require(receipt["merged"] is True and valid_commit_id(receipt["sha"]), "unconfirmed GitHub merge receipt")
        print(f"Merged PR {arm.pr}: {receipt['sha']}", flush=True)
    except (OSError, http.client.HTTPException, ValueError, KeyError, TypeError) as error:
        raise Stop("merge outcome unknown. Inspect the PR and this run before any further action") from error
    finally:
        conn.close()


def execute(arm, local):
    command(arm)
    current(arm, arm.head)
    protection()
    fetch(local)
    require((local.tip("main"), local.tip(SOURCE)) == (arm.base, arm.head), "fetched tips differ from arm")
    parent = git(local.git_dir, "merge-base", "--all", arm.base, arm.head)
    require(valid_commit_id(parent), "ambiguous fixture ancestry")
    fixture(local, parent, arm.head)
    head = local.rebase(arm.head, arm.base)
    tree = fixture(local, arm.base, head)
    if head != arm.head:
        current(arm, arm.head)
        command(arm)
        publish(local, arm, head)
    deadline = time.monotonic() + 35 * 60
    while time.monotonic() < deadline:
        command(arm)
        pr = current(arm, head, arm.head)
        if pr and green(arm, head) and tested_tree(pr, arm, head, tree):
            protection()
            pr = current(arm, head)
            require(tested_tree(pr, arm, head, tree), "merge candidate changed")
            require(green(arm, head), "required CI changed before submission")
            command(arm)
            print(f"Submitting one rebase merge for PR {arm.pr}, main {arm.base}, head {head}", flush=True)
            submit(arm, head)
            return
        time.sleep(20)
    raise Stop("timed out waiting for exact PR CI")


def main():
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    arm = authorization(os.environ, event)
    with tempfile.TemporaryDirectory() as tmp:
        git("init", "--bare", "--quiet", "--template=", tmp)
        execute(arm, LocalGit(tmp))


if __name__ == "__main__":
    main()
