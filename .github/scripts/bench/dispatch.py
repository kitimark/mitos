"""Transport for Dispatch.lean. Never check out the measured revision."""
from datetime import datetime, timedelta, timezone
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from urllib.parse import quote, urlencode

REPO = "kitimark/mitos"
ID = 1448527965
OWNER = 31288625
API = "https://api.github.com/repos/" + REPO
WORKFLOW = ".github/workflows/bench.yml"
STAMP = "%Y-%m-%dT%H:%M:%SZ"


def require(condition):
    if not condition:
        raise ValueError("invalid or stale benchmark request")


def positive(value):
    require(type(value) is int and value > 0)
    return value


def owner(user):
    return (user["id"], user["type"], user["login"]) == (OWNER, "User", "kitimark")


def timestamp(text):
    return datetime.strptime(text, STAMP).replace(tzinfo=timezone.utc)


def original(comment):
    return (owner(comment["user"]) and comment.get("performed_via_github_app") is None
            and comment["created_at"] == comment["updated_at"])


def event():
    env = os.environ
    data = json.loads(Path(env["GITHUB_EVENT_PATH"]).read_bytes())
    repo, issue, comment = data["repository"], data["issue"], data["comment"]
    pr = positive(issue["number"])
    positive(comment["id"])
    require(env["GITHUB_REPOSITORY"] == repo["full_name"] == REPO and repo["id"] == ID
            and env["GITHUB_REPOSITORY_ID"] == str(ID) and owner(repo["owner"])
            and env["GITHUB_EVENT_NAME"] == "issue_comment" and data["action"] == "created"
            and env["GITHUB_REF"] == "refs/heads/main" and repo["default_branch"] == "main"
            and env["GITHUB_WORKFLOW_REF"] == f"{REPO}/{WORKFLOW}@refs/heads/main"
            and env["GITHUB_WORKFLOW_SHA"] == env["GITHUB_SHA"]
            and env["GITHUB_RUN_ATTEMPT"] == "1" and env["GITHUB_ACTOR_ID"] == str(OWNER)
            and env["GITHUB_ACTOR"] == "kitimark" and owner(data["sender"])
            and issue["state"] == "open" and issue.get("draft", False) is False
            and issue["pull_request"]["url"] == f"{API}/pulls/{pr}"
            and comment["issue_url"] == f"{API}/issues/{pr}" and original(comment)
            and timedelta(0) <= datetime.now(timezone.utc) - timestamp(comment["created_at"]) < timedelta(hours=3))
    return pr, comment


def get(path, **query):
    url = f"repos/{REPO}/{path}"
    if query:
        url += "?" + urlencode(query)
    raw = subprocess.check_output(
        ["gh", "api", "--hostname", "github.com", "--method", "GET",
         "-H", "Cache-Control: no-cache", url],
        stderr=subprocess.DEVNULL, timeout=30)
    return json.loads(raw)


def transitions(pr, created):
    # issue_comment does not capture the original target branch. No transition
    # to or from an eligible state may intervene, even before the first read.
    query = """query($pr: Int!, $since: DateTime!) {
      repository(owner:"kitimark", name:"mitos") {
        pullRequest(number:$pr) {
          timelineItems(first:1, since:$since, itemTypes:[
            BASE_REF_CHANGED_EVENT, AUTOMATIC_BASE_CHANGE_SUCCEEDED_EVENT, CLOSED_EVENT,
            REOPENED_EVENT, READY_FOR_REVIEW_EVENT, CONVERT_TO_DRAFT_EVENT
          ]) { nodes { __typename } }
        }
      }
    }"""
    raw = subprocess.check_output(
        ["gh", "api", "--hostname", "github.com", "graphql", "-f", "query=" + query,
         "-F", f"pr={pr}", "-f", "since=" + created], stderr=subprocess.DEVNULL, timeout=30)
    result = json.loads(raw)
    require("errors" not in result and
            result["data"]["repository"]["pullRequest"]["timelineItems"]["nodes"] == [])


def stale(reason):
    # Only fixed messages go to Actions. A stale request cannot write on the PR.
    message = (reason + " Rebase the PR onto the latest `main` if needed, wait for both tips "
               "to settle, then post a new `/bench` comment. Do not rerun this job.")
    print("::error::" + message, file=sys.stderr)
    if path := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(path, "a", encoding="utf-8") as summary:
            print("**Sample benchmark stopped.**", message, file=summary)
    raise ValueError(message)


def branch(side, created):
    name = side["ref"]
    require(side["repo"]["full_name"] == REPO and side["repo"]["id"] == ID
            and name and all(part not in ("", ".", "..") for part in name.split("/")))
    ref = "refs/heads/" + name
    # The PR API can lag. Also reject a force-push away and back after the request.
    tip = get("git/ref/heads/" + quote(name, safe="/"))
    require(tip["ref"] == ref and tip["object"]["type"] == "commit")
    if tip["object"]["sha"] != side["sha"]:
        stale("The PR base differs from the live main tip." if name == "main" else
              "The PR head differs from its live branch tip.")
    activity, = get("activity", ref=ref, direction="desc", per_page=1)
    require(activity["ref"] == ref)
    if activity["after"] != side["sha"] or timestamp(activity["timestamp"]) >= timestamp(created):
        stale("The main tip changed or is too recent." if name == "main" else
              "The PR tip changed or is too recent.")


def merge_base(base, head):
    # IO glue. Compare immutable commit IDs even when the runner has a shallow checkout.
    require(all(re.fullmatch("[0-9a-f]{40}", sha) for sha in (base, head)))
    comparison = get(f"compare/{base}...{head}", per_page=1)
    require(comparison["base_commit"]["sha"] == base)
    common = comparison["merge_base_commit"]["sha"]
    require(re.fullmatch("[0-9a-f]{40}", common))
    return common


def deliveries(pr, comment, run, base):
    # Run names are fixed by the trusted workflow. A redelivery gets a
    # different run id. Only the earliest may spend the measurement budget.
    result = get("actions/workflows/bench.yml/runs", actor="kitimark", event="issue_comment",
                 created=">=" + comment["created_at"], per_page=100)
    rows = result["workflow_runs"]
    require(positive(result["total_count"]) == len(rows) <= 100)
    ids = []
    for row in rows:
        if row["display_title"] == f"Sample PR {pr} request {comment['id']}":
            ids.append(positive(row["id"]))
            if row["id"] == run:
                require(row["repository"]["id"] == ID and row["actor"]["id"] == OWNER
                        and row["event"] == "issue_comment" and row["path"] == WORKFLOW
                        and row["head_sha"] == base and row["run_attempt"] == 1)
    require(len(set(ids)) == len(ids))
    return ids


def history(pr, comment):
    since = timestamp(comment["created_at"]) - timedelta(seconds=1)
    rows = get(f"issues/{pr}/comments", since=since.strftime(STAMP), per_page=100)
    require(type(rows) is list and len(rows) < 100)
    result = []
    for row in rows:
        if not owner(row["user"]) or row.get("performed_via_github_app") is not None:
            continue
        require(row["issue_url"] == comment["issue_url"])
        if row["id"] == comment["id"]:
            require(original(row) and row["created_at"] == comment["created_at"]
                    and row["body"] == comment["body"])
        result.append(dict(id=positive(row["id"]), body=row["body"], edited=not original(row)))
    return result


def compile_policy(folder):
    # Trusted, per-invocation modules only. No Lake dependencies or Actions cache.
    env = dict(PATH=os.environ["PATH"], HOME=os.environ["HOME"], LEAN_PATH=folder)
    for module in ("PR/Commands", "Bench/Compare"):
        dest = Path(folder) / (module + ".olean")
        dest.parent.mkdir()
        subprocess.run(["lean", "-o", dest, "tools/" + module + ".lean"], env=env, check=True, timeout=60)
    return env


def authorize(expected):
    pr, comment = event()
    run = positive(int(os.environ["GITHUB_RUN_ID"]))
    base = os.environ["GITHUB_SHA"]
    with tempfile.TemporaryDirectory() as folder:
        env = compile_policy(folder)
        ids = deliveries(pr, comment, run, base)
        pull = get(f"pulls/{pr}")
        require(pull["number"] == pr and pull["head"]["ref"] != "main" and pull["base"]["ref"] == "main")
        transitions(pr, comment["created_at"])
        for side in ("base", "head"):
            branch(pull[side], comment["created_at"])
        head = pull["head"]["sha"]
        if pull["base"]["sha"] != base:
            stale("The main tip changed after this request.")
        snapshot = dict(body=comment["body"], request=comment["id"], run=run, deliveries=ids,
                        state=pull["state"], draft=pull["draft"], target=pull["base"]["ref"],
                        baseRepo=pull["base"]["repo"]["id"], headRepo=pull["head"]["repo"]["id"],
                        base=pull["base"]["sha"], head=head, expectedBase=base,
                        mergeBase=merge_base(base, head),
                        expectedHead=head if expected is None else expected,
                        comments=history(pr, comment))
        result = subprocess.run(["lean", "-DwarningAsError=true", "--run", ".github/scripts/bench/Dispatch.lean"],
                                input=json.dumps(snapshot) + "\n", text=True, env=env, timeout=60)
        if result.returncode == 3:
            stale("The PR does not include the current main tip.")
        result.check_returncode()
    return dict(pr=pr, comment=comment["id"], base=base, head=head, run=run)


def recheck():
    require(os.environ["BENCH_BASE"] == os.environ["GITHUB_SHA"])
    return authorize(os.environ["BENCH_HEAD_SHA"])


def main(mode):
    if mode == "filter":
        # Cheap rejection before installing Lean. Only Dispatch.lean authorizes.
        if event()[1]["body"].strip(" \t\r\n") != "/bench":
            return
        value = "sample=true"
    elif mode == "request":
        value = "head=" + authorize(None)["head"]
    elif mode == "recheck":
        recheck()
        return
    else:
        raise ValueError()
    with open(os.environ["GITHUB_OUTPUT"], "a") as output:
        print(value, file=output)


if __name__ == "__main__":
    try:
        main(sys.argv[1])
    except Exception:
        sys.exit("Benchmark request could not be verified. Check the comment, revisions and run.")
