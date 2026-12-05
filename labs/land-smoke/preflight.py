import argparse
import json
import os
import subprocess
import sys
import tempfile
import time
from dataclasses import asdict, dataclass
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from pathlib import Path
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "gate"))
from land_local_git import GitError, LocalGit, git, valid_commit_id


REPO = "kitimark/mitos"
REPO_ID = 1448527965
OWNER_ID = 31288625
TOPIC = "land-smoke/positive-once"
MARKER = "labs/land-smoke/positive.txt"
PAYLOAD = "Land positive smoke\n"
GATE = {"context": "gate", "integration_id": 15368}


class Stop(Exception):
    pass


def require(condition, message):
    if not condition:
        raise Stop(message)


def positive(value):
    return type(value) is int and value > 0


def read(path):
    route = f"repos/{REPO}" + (f"/{path}" if path else "")
    reply = subprocess.run(["gh", "api", "--hostname", "github.com", "--method", "GET", "--include",
                            "-H", "Cache-Control: no-cache", "-H", "X-GitHub-Api-Version: 2026-03-10", route],
                           stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=30)
    headers, sep, body = reply.stdout.partition("\n\n")
    lines = headers.splitlines()
    require(reply.returncode == 0 and sep and lines[0].split()[1] == "200", f"GitHub GET unavailable: {route}")
    fields = dict(line.split(": ", 1) for line in lines[1:] if ": " in line)
    fields = {k.lower(): v for k, v in fields.items()}
    require('rel="next"' not in fields.get("link", ""), f"incomplete GitHub read: {route}")
    return json.loads(body), parsedate_to_datetime(fields["date"])


def get(path):
    return read(path)[0]


def policy():
    repo = get("")
    require((repo["id"], repo["full_name"], repo["owner"]["id"], repo["owner"]["type"], repo["default_branch"])
            == (REPO_ID, REPO, OWNER_ID, "User", "main") and repo["fork"] is False and repo["archived"] is False,
            "repository identity changed")
    require(repo["allow_rebase_merge"] is True and repo["allow_squash_merge"] is False
            and repo["allow_merge_commit"] is False, "expected rebase-only merging")
    rules = [r for r in get("rules/branches/main") if r["type"] == "required_status_checks"]
    require(len(rules) == 1 and positive(rules[0]["ruleset_id"]), "ambiguous main ruleset")
    rule = rules[0]
    params = rule["parameters"]
    require(params["strict_required_status_checks_policy"] is True and params["required_status_checks"] == [GATE],
            "main must require the strict GitHub Actions gate")
    detail = get(f"rulesets/{rule['ruleset_id']}")
    require(detail["id"] == rule["ruleset_id"] and detail["enforcement"] == "active" and detail["source"] == REPO
            and detail["source_type"] == "Repository" and detail["bypass_actors"] == [],
            "could not confirm the active repository ruleset and its empty bypass list")
    others = get("rules/branches/" + quote(TOPIC, safe=""))
    require(isinstance(others, list), "unreadable source rules")
    return {"repository": REPO, "main_ruleset": detail["id"], "required_check": GATE,
            "strict": True, "source_rules": [r["type"] for r in others], "write_enabled": False}


@dataclass(frozen=True)
class Pins:
    pr: int
    head: str
    base: str


def current(pins):
    require(positive(pins.pr) and valid_commit_id(pins.base) and valid_commit_id(pins.head), "invalid pins")
    prs = get(f"pulls?state=open&base=main&head=kitimark:{quote(TOPIC, safe='')}&per_page=2")
    require(isinstance(prs, list) and len(prs) == 1, "expected one open smoke PR on the dedicated branch")
    p = prs[0]
    require(p["number"] == pins.pr and p["state"] == "open" and p["draft"] is False
            and p["base"]["ref"] == "main" and p["head"]["ref"] == TOPIC
            and (p["head"]["sha"], p["base"]["sha"]) == (pins.head, pins.base)
            and all(side["repo"]["id"] == REPO_ID and side["repo"]["full_name"] == REPO for side in (p["base"], p["head"])),
            "the PR does not match the armed same-repository head and target")
    for ref, sha in (("main", pins.base), (TOPIC, pins.head)):
        result = get(f"git/ref/heads/{ref}")
        require(result["ref"] == f"refs/heads/{ref}" and result["object"] == {
            "sha": sha, "type": "commit", "url": f"https://api.github.com/repos/{REPO}/git/commits/{sha}"},
            "a pinned ref moved")


def fetch(directory):
    args = ["git", "--git-dir", str(directory), "-c", "core.hooksPath=/dev/null",
            "-c", "http.followRedirects=false", "-c", "credential.helper=", "-c", "fetch.fsckObjects=true",
            "fetch", "--no-tags", "--no-recurse-submodules", "https://github.com/kitimark/mitos.git",
            "refs/heads/main:refs/heads/main", f"refs/heads/{TOPIC}:refs/heads/{TOPIC}"]
    env = {"PATH": os.environ["PATH"], "LC_ALL": "C", "GIT_ALLOW_PROTOCOL": "https", "GIT_TERMINAL_PROMPT": "0",
           "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull}
    result = subprocess.run(args, env=env, stdin=subprocess.DEVNULL, capture_output=True, timeout=120)
    require(result.returncode == 0, "could not fetch the two public refs into temporary storage")


def fixture(local, parent, head):
    d = local.git_dir
    require(git(d, "rev-list", "--parents", "-1", head) == f"{head} {parent}", "expected one linear fixture commit")
    require(not git(d, "ls-tree", "-z", parent, "--", MARKER), "the one-use fixture path already exists")
    for path in ("labs/land-smoke/preflight.py", "gate/land_local_git.py"):
        oid = git("hash-object", "--no-filters", ROOT / path)
        require(git(d, "ls-tree", parent, "--", path) == f"100644 blob {oid}\t{path}",
                "use the reviewed preflight from main and create the fixture after staging is merged")
    oid = git(d, "hash-object", "-w", "--stdin", input_text=PAYLOAD)
    git(d, "read-tree", parent)
    git(d, "update-index", "--add", "--cacheinfo", f"100644,{oid},{MARKER}")
    require(git(d, "write-tree") == git(d, "rev-parse", f"{head}^{{tree}}"), "fixture contains an unapproved change")


def replay(pins):
    with tempfile.TemporaryDirectory(prefix="mitos-land-smoke-") as tmp:
        directory = Path(tmp) / "objects.git"
        git("init", "--bare", "--quiet", "--template=", directory)
        fetch(directory)
        local = LocalGit(directory)
        require((local.tip("main"), local.tip(TOPIC)) == (pins.base, pins.head), "fetched refs differ from pins")
        fork = git(local.git_dir, "merge-base", "--all", pins.base, pins.head)
        require(valid_commit_id(fork), "ambiguous merge base")
        fixture(local, fork, pins.head)
        candidate = local.rebase(pins.head, pins.base)
        fixture(local, pins.base, candidate)
        return candidate


def commands(pins, fence):
    stamp = fence.strftime("%Y-%m-%dT%H:%M:%SZ")
    rows, observed = read(f"issues/{pins.pr}/comments?since={stamp}&per_page=100")
    require(isinstance(rows, list), "incomplete comment observation")
    seen = set()
    land = []
    for row in rows:
        created = utc(row["created_at"])
        if created <= fence:
            continue
        require(created <= observed, "fresh comment is later than the observation")
        ident = row["id"]
        require(positive(ident) and ident not in seen, "ambiguous fresh comment ID")
        seen.add(ident)
        require(row["issue_url"] == f"https://api.github.com/repos/{REPO}/issues/{pins.pr}"
                and row["html_url"] == f"https://github.com/{REPO}/pull/{pins.pr}#issuecomment-{ident}",
                "comment belongs to another PR")
        actor = row["user"]
        require(positive(actor["id"]), "unreadable comment author")
        if actor["id"] != OWNER_ID:
            continue
        require(actor["type"] == "User" and actor["login"] == "kitimark", "owner attribution changed")
        app = row["performed_via_github_app"]
        if app is not None:
            require(isinstance(app, dict) and positive(app.get("id")), "unreadable posting App")
            continue
        require(isinstance(row["body"], str) and row["created_at"] == row["updated_at"], "edited or unreadable owner comment")
        require(row["body"] != "/hold", "withdrawn by visible owner /hold")
        if row["body"] == "/land":
            land.append(ident)
    require(len(land) <= 1, "multiple fresh owner requests")
    return land, observed


def utc(value):
    parsed = datetime.strptime(value, "%Y-%m-%dT%H:%M:%SZ")
    return parsed.replace(tzinfo=timezone.utc)


def gate(pins, candidate):
    if candidate != pins.head:
        return {"state": "local candidate has no hosted result", "candidate": candidate}
    results = get(f"commits/{candidate}/check-runs?check_name=gate&filter=latest&per_page=2")
    if results["total_count"] == 0 and results["check_runs"] == []:
        return {"state": "gate missing", "candidate": candidate}
    require(results["total_count"] == len(results["check_runs"]) == 1, "ambiguous required check")
    check = results["check_runs"][0]
    require(check["name"] == "gate" and check["head_sha"] == candidate and check["app"]["id"] == 15368,
            "check does not identify the required GitHub Actions gate on the candidate")
    runs = get(f"actions/workflows/ci.yml/runs?event=pull_request&head_sha={candidate}&per_page=1")
    run, = runs["workflow_runs"]
    refs = run["pull_requests"]
    require(positive(run["id"]) and positive(run["run_attempt"]) and run["path"] == ".github/workflows/ci.yml"
            and run["event"] == "pull_request" and run["repository"]["id"] == REPO_ID
            and run["head_repository"]["id"] == REPO_ID and run["head_sha"] == candidate and run["head_branch"] == TOPIC
            and positive(run["check_suite_id"]) and check["check_suite"]["id"] == run["check_suite_id"] and positive(check["id"])
            and len(refs) == 1 and refs[0]["number"] == pins.pr
            and all(refs[0][side]["repo"]["id"] == REPO_ID for side in ("base", "head"))
            and (refs[0]["base"]["ref"], refs[0]["base"]["sha"], refs[0]["head"]["ref"], refs[0]["head"]["sha"])
            == ("main", pins.base, TOPIC, candidate), "CI run does not match the armed PR, base and head")
    jobs = get(f"actions/runs/{run['id']}/attempts/{run['run_attempt']}/jobs?per_page=100")
    matches = [j for j in jobs["jobs"] if j["name"] == "gate"]
    job, = matches
    require(jobs["total_count"] == len(jobs["jobs"]) and job["id"] == check["id"] and job["run_id"] == run["id"]
            and job["run_attempt"] == run["run_attempt"] and job["head_sha"] == candidate
            and job["status"] == check["status"] and job["conclusion"] == check["conclusion"]
            and check["details_url"] == f"https://github.com/{REPO}/actions/runs/{run['id']}/job/{job['id']}",
            "check does not match the current attempt and job")
    status = "pending"
    if check["status"] == run["status"] == "completed":
        status = "success" if check["conclusion"] == run["conclusion"] == "success" else "unsuccessful"
    return {"state": status, "check_conclusion": check["conclusion"], "run_conclusion": run["conclusion"],
            "candidate": candidate, "job": check["details_url"], "run_attempt": run["run_attempt"],
            "actual_checkout": "unverified (PR workflow defaults to the GitHub merge ref)"}


def preflight(pins):
    protection = policy()
    current(pins)
    candidate = replay(pins)
    current(pins)
    _, server = read("git/ref/heads/main")
    now = datetime.now(timezone.utc)
    require(abs((server - now).total_seconds()) <= 5, "server and local clocks disagree")
    fence = max(server, now).replace(microsecond=0) + timedelta(seconds=8)
    deadline = time.monotonic() + 600
    print(f"Armed PR #{pins.pr} {pins.head} on main {pins.base}. Post /land strictly after {fence.isoformat()}.",
          file=sys.stderr, flush=True)
    while time.monotonic() < deadline:
        found, first_read = commands(pins, fence)
        if found:
            current(pins)
            evidence = gate(pins, candidate)
            current(pins)
            final, observed = commands(pins, fence)
            require(final == found and observed >= first_read, "final command observation changed or regressed")
            require(time.monotonic() < deadline, "arm expired during the final observation")
            return {**asdict(pins), **protection, "command_id": found[0], "after": fence.isoformat(),
                    "last_comment_read": observed.isoformat(), "required_check_observation": evidence, "result": "read-only observation"}
        time.sleep(5)
    raise Stop("arm expired without a fresh visible owner command")


def main():
    parser = argparse.ArgumentParser(description="Read-only positive smoke preflight for one Mitos PR")
    subs = parser.add_subparsers(dest="command", required=True)
    subs.add_parser("policy")
    arm = subs.add_parser("arm")
    arm.add_argument("pr", type=int)
    arm.add_argument("head")
    arm.add_argument("base")
    args = parser.parse_args()
    try:
        result = policy() if args.command == "policy" else preflight(Pins(args.pr, args.head, args.base))
        print(json.dumps(result, indent=2, sort_keys=True))
        if args.command == "arm" and result["required_check_observation"]["state"] != "success":
            raise Stop("the armed candidate lacks a confirmed green hosted gate")
    except (Stop, GitError, OSError, KeyError, ValueError, IndexError, TypeError, subprocess.SubprocessError) as error:
        parser.exit(1, f"Smoke preflight stopped: {error}\n")


if __name__ == "__main__":
    main()
