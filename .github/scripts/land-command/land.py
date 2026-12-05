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
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "gate"))
from land_local_git import LocalGit, branch_ref, git, valid_commit_id

REPO = "kitimark/mitos"
REPO_ID = 1448527965
OWNER_ID = 31288625
API = f"https://api.github.com/repos/{REPO}"
WEB = f"https://github.com/{REPO}"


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
class Request:
    pr: int
    repository: str
    source: str
    head: str
    base: str
    created: str
    comment: int


def authorization(env, event):
    repo, issue, comment = event["repository"], event["issue"], event["comment"]
    pr = issue["number"]
    require(env["GITHUB_REPOSITORY"] == repo["full_name"] == REPO and repo["id"] == REPO_ID
            and owner(repo["owner"]) and env["GITHUB_EVENT_NAME"] == "issue_comment" and event["action"] == "created"
            and env["GITHUB_REF"] == "refs/heads/main"
            and env["GITHUB_RUN_ATTEMPT"] == "1" and env["GITHUB_ACTOR_ID"] == str(OWNER_ID)
            and env["GITHUB_ACTOR"] == "kitimark" and owner(event["sender"]), "unexpected workflow invocation")
    require(positive(pr) and issue["pull_request"]["url"] == f"{API}/pulls/{pr}"
            and positive(comment["id"]) and owner(comment["user"]) and comment["body"] == "/land"
            and comment.get("performed_via_github_app") is None and comment["created_at"] == comment["updated_at"]
            and timestamp(comment["created_at"]) <= datetime.now(timezone.utc),
            "expected a fresh original owner /land on this PR")
    pull = read_pr(pr)
    repository = pull["head"]["repo"]["full_name"]
    require(re.fullmatch(r"[a-zA-Z0-9-]+/[a-zA-Z0-9_.-]+", repository) and repository.split("/")[1] not in (".", ".."), "invalid GitHub source repository")
    source = pull["head"]["ref"]
    ref = branch_ref(source)
    require((repository.casefold(), source.casefold()) != (REPO, "main"), "Mitos main cannot be a source")
    head, base = pull["head"]["sha"], pull["base"]["sha"]
    require(valid_commit_id(head) and valid_commit_id(base), "invalid PR commits")
    activity, = get(f"activity?ref={quote(ref, safe='')}&direction=desc&per_page=1", repository, latest=True)
    require(activity["ref"] == ref and activity["after"] == head
            and timestamp(activity["timestamp"]) < timestamp(comment["created_at"]), "source changed at or after /land")
    return Request(pr, repository, source, head, base, comment["created_at"], comment["id"])


def get(path, repository=REPO, *, latest=False):
    result = subprocess.run(["gh", "api", "--hostname", "github.com", "--method", "GET", "--include",
                             "-H", "Cache-Control: no-cache", "-H", "X-GitHub-Api-Version: 2026-03-10", f"repos/{repository}/{path}"],
                            env={"PATH": os.environ["PATH"], "GH_TOKEN": os.environ["GH_TOKEN"]},
                            capture_output=True, text=True, timeout=30)
    require(result.returncode == 0, f"GitHub GET {repository}/{path.split('?')[0]} failed: {result.stderr.strip()}")
    headers, separator, body = result.stdout.partition("\n\n")
    require(separator and headers.splitlines()[0].split()[1] == "200"
            and (latest or 'rel="next"' not in headers.lower()), f"failed or incomplete GitHub GET: {path.split('?')[0]}")
    return json.loads(body)


def command(req):
    since = (timestamp(req.created) - timedelta(seconds=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
    rows = get(f"issues/{req.pr}/comments?since={since}&per_page=100")
    found = False
    for row in rows:
        if row["id"] < req.comment or row["user"]["id"] != OWNER_ID or row.get("performed_via_github_app"):
            continue
        require(owner(row["user"]) and row["issue_url"] == f"{API}/issues/{req.pr}"
                and isinstance(row["body"], str), "unreadable owner comment")
        if row["id"] == req.comment:
            found = row["body"] == "/land" and row["created_at"] == row["updated_at"] == req.created
        else:
            require(row["body"] not in ("/hold", "/land"), "owner withdrew or replaced this command")
    require(found, "original owner command missing or edited")


def expect_ref(ref, oid, repository=REPO):
    actual = get(f"git/ref/heads/{quote(ref, safe='/')}", repository)
    require(actual["ref"] == f"refs/heads/{ref}" and actual["object"]["type"] == "commit"
            and actual["object"]["sha"] == oid, "branch moved")


def read_pr(number):
    pr = get(f"pulls/{number}")
    require(pr["number"] == number and pr["state"] == "open" and pr["base"]["ref"] == "main"
            and pr["base"]["repo"]["id"] == REPO_ID and pr["base"]["repo"]["full_name"] == REPO,
            "expected an open PR targeting kitimark/mitos main")
    require(pr["head"]["repo"], "GitHub reports the PR source repository is unavailable")
    return pr


def current(req, head):
    pr = read_pr(req.pr)
    require(pr["head"]["repo"]["full_name"] == req.repository and pr["head"]["ref"] == req.source and pr["head"]["sha"] == head
            and pr["base"]["sha"] == req.base, "PR source or base changed")
    expect_ref("main", req.base)
    expect_ref(req.source, head, req.repository)


def network_git(local, *args):
    env = {"PATH": os.environ["PATH"], "GH_TOKEN": os.environ["GH_TOKEN"], "GIT_CONFIG_NOSYSTEM": "1",
           "GIT_CONFIG_GLOBAL": os.devnull, "GIT_TERMINAL_PROMPT": "0", "GIT_ALLOW_PROTOCOL": "https"}
    return subprocess.run(["git", local.git_dir, "-c", "core.hooksPath=/dev/null", "-c", "http.followRedirects=false",
                           "-c", "credential.helper=", "-c", "credential.helper=!gh auth git-credential", *args],
                          env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, text=True, check=True, timeout=120).stdout


def fetch(local, number):
    network_git(local, "fetch", "--no-tags", "--no-recurse-submodules", WEB + ".git",
                "refs/heads/main:refs/heads/main", f"refs/pull/{number}/head:refs/heads/source")


def publish(local, req, candidate):
    ref = branch_ref(req.source)
    refspec = f"{candidate}:{ref}"
    output = network_git(local, "push", "--porcelain", "--no-follow-tags", f"--force-with-lease={ref}:{req.head}",
                         f"https://github.com/{req.repository}.git", refspec)
    rows = [line.split("\t") for line in output.splitlines() if "\t" in line]
    require(len(rows) == 1 and len(rows[0]) == 3 and rows[0][:2] == ["+", refspec],
            "Git did not report a forced update to the PR source")
    expect_ref(req.source, candidate, req.repository)
    print(f"Published {ref} from {req.head} to {candidate} on base {req.base}", flush=True)


def green(req):
    result = subprocess.run(["gh", "pr", "checks", str(req.pr), "--repo", REPO, "--required", "--json", "name,bucket"],
                            capture_output=True, text=True, timeout=30)
    if result.returncode and result.stderr.strip() in (
            f"no checks reported on the '{req.source}' branch", f"no required checks reported on the '{req.source}' branch"):
        return False
    result.check_returncode()
    checks = json.loads(result.stdout)
    for check in checks:
        require(check["bucket"] in ("pending", "pass", "skipping"), f"required check {check['name']} is {check['bucket']}")
    return bool(checks) and all(check["bucket"] != "pending" for check in checks)


def submit(req, head):
    conn = http.client.HTTPSConnection("api.github.com", timeout=30)
    try:
        conn.request("PUT", f"/repos/{REPO}/pulls/{req.pr}/merge",
                     body=json.dumps({"sha": head, "merge_method": "rebase"}),
                     headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"], "User-Agent": "mitos-land",
                              "Content-Type": "application/json", "Accept": "application/vnd.github+json",
                              "X-GitHub-Api-Version": "2026-03-10"})
        reply = conn.getresponse()
        require(reply.status == 200, f"merge returned HTTP {reply.status}. Inspect the PR before any further action")
        receipt = json.loads(reply.read())
        require(receipt["merged"] is True and valid_commit_id(receipt["sha"]), "unconfirmed GitHub merge receipt")
        print(f"Merged PR {req.pr}: {receipt['sha']}", flush=True)
    except (OSError, http.client.HTTPException, ValueError, KeyError, TypeError) as error:
        raise Stop("merge outcome unknown. Inspect the PR and this run before any further action") from error
    finally:
        conn.close()


def execute(req, local):
    command(req)
    current(req, req.head)
    fetch(local, req.pr)
    require((local.tip("main"), local.tip("source")) == (req.base, req.head), "fetched tips changed")
    fork = git(local.git_dir, "merge-base", "--all", req.base, req.head)
    head = req.head
    if fork != req.base:
        with tempfile.TemporaryDirectory() as work:
            git(local.git_dir, "worktree", "add", "--detach", work, req.head)
            git("-C", work, "rebase", "--rebase-merges", "--reapply-cherry-picks", "--empty=keep", req.base)
            head = git("-C", work, "rev-parse", "HEAD")
    if head != req.head:
        current(req, req.head)
        command(req)
        publish(local, req, head)
    deadline = time.monotonic() + 35 * 60
    while time.monotonic() < deadline:
        command(req)
        expect_ref(req.source, head, req.repository)
        expect_ref("main", req.base)
        if read_pr(req.pr)["head"]["sha"] == head and green(req):
            current(req, head)
            command(req)
            submit(req, head)
            return
        time.sleep(20)
    raise Stop("timed out waiting for exact PR CI")


def main():
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    req = authorization(os.environ, event)
    with tempfile.TemporaryDirectory() as tmp:
        git("init", "--bare", "--quiet", "--template=", tmp)
        execute(req, LocalGit(tmp))


if __name__ == "__main__":
    main()
