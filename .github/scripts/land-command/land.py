import http.client
import json
import os
import re
import subprocess
import sys
from time import monotonic, sleep
from dataclasses import asdict, dataclass
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import NamedTuple
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "gate"))
from land_local_git import GitError, LocalGit, branch_ref, git, valid_commit_id

REPO = "kitimark/mitos"
REPO_ID = 1448527965
OWNER_ID = 31288625
API = f"https://api.github.com/repos/{REPO}"
WEB = f"https://github.com/{REPO}"
API_VERSION = "2026-03-10"
READ_ATTEMPTS = 4
READ_BACKOFF = 2


class Stop(RuntimeError):
    def __init__(self, message, notice=None):
        super().__init__(message)
        self.notice = notice


def require(ok, message):
    if not ok:
        raise Stop(message)


def positive(n):
    return type(n) is int and n > 0


def timestamp(s):
    return datetime.strptime(s, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)


def word(body):
    said = body.strip(" \t\r\n") if isinstance(body, str) else None
    return said if said in ("/land", "/hold") else None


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


def owner_event(env, event):
    repo, issue, comment = event["repository"], event["issue"], event["comment"]
    pr = issue["number"]
    require(env["GITHUB_REPOSITORY"] == repo["full_name"] == REPO and repo["id"] == REPO_ID
            and owner(repo["owner"]) and env["GITHUB_EVENT_NAME"] == "issue_comment" and event["action"] == "created"
            and env["GITHUB_REF"] == "refs/heads/main"
            and env["GITHUB_RUN_ATTEMPT"] == "1" and env["GITHUB_ACTOR_ID"] == str(OWNER_ID)
            and env["GITHUB_ACTOR"] == "kitimark" and owner(event["sender"]), "unexpected workflow invocation")
    require(positive(pr) and issue["state"] == "open" and issue["pull_request"]["url"] == f"{API}/pulls/{pr}"
            and positive(comment["id"]) and owner(comment["user"]) and word(comment["body"]) == "/land"
            and comment.get("performed_via_github_app") is None and comment["created_at"] == comment["updated_at"]
            and timestamp(comment["created_at"]) <= datetime.now(timezone.utc),
            "expected a fresh original owner /land on this PR")
    return pr


def authorization(env, event):
    pr = owner_event(env, event)
    comment = event["comment"]
    pull = read_pr(pr)
    repository = pull["head"]["repo"]["full_name"]
    require(re.fullmatch(r"[a-zA-Z0-9_-]+/[a-zA-Z0-9_.-]+", repository) and repository.split("/")[1] not in (".", ".."), "invalid GitHub source repository")
    source = pull["head"]["ref"]
    ref = branch_ref(source)
    require((repository.casefold(), source) != (REPO, "main"), "Mitos main cannot be a source")
    head = pull["head"]["sha"]
    base = read_ref("main")
    require(valid_commit_id(head), "invalid PR head")
    activity_rows = get(f"activity?ref={quote(ref, safe='')}&direction=desc&per_page=1", repository)
    require(len(activity_rows) == 1, "GitHub did not identify the last update of the source branch")
    activity = activity_rows[0]
    if not (activity["ref"] == ref and activity["after"] == head
            and timestamp(activity["timestamp"]) < timestamp(comment["created_at"])):
        raise Stop("the PR branch changed at or after /land", "moved")
    return Request(pr, repository, source, head, base, comment["created_at"], comment["id"])


def get(path, repository=REPO, *, pages=False):
    args = ["gh", "api", "--hostname", "github.com", "--method", "GET", "-H", "Cache-Control: no-cache"]
    if pages:
        args.extend(["--paginate", "--slurp"])
    reason = ""
    for attempt in range(READ_ATTEMPTS):
        if attempt:
            sleep(READ_BACKOFF * 2 ** (attempt - 1))
        try:
            result = subprocess.run([*args, f"repos/{repository}/{path}"], capture_output=True, text=True, timeout=60)
        except subprocess.TimeoutExpired:
            reason = "timed out after 60s"
            continue
        if result.returncode == 0:
            break
        reason = f"exit {result.returncode}: {(result.stderr or result.stdout).strip()[:300]}"
    else:
        raise Stop(f"GitHub state could not be read ({path.split('?')[0]}, {READ_ATTEMPTS} attempts): {reason}")
    data = json.loads(result.stdout)
    return [row for page in data for row in page] if pages else data


def check_transitions(req):
    query = """query($pr: Int!, $since: DateTime!) {
      repository(owner:"kitimark", name:"mitos") {
        pullRequest(number:$pr) {
          timelineItems(first:1, since:$since, itemTypes:[
            BASE_REF_CHANGED_EVENT, AUTOMATIC_BASE_CHANGE_SUCCEEDED_EVENT, CLOSED_EVENT, REOPENED_EVENT
          ]) { nodes { __typename } }
        }
      }
    }"""
    result = subprocess.run(["gh", "api", "graphql", "-f", f"query={query}", "-F", f"pr={req.pr}", "-f", f"since={req.created}"],
                            capture_output=True, text=True, check=True, timeout=30)
    rows = json.loads(result.stdout)["data"]["repository"]["pullRequest"]["timelineItems"]["nodes"]
    require(rows == [], "PR target or open state changed since /land")


def comments(pr, created):
    since = (timestamp(created) - timedelta(seconds=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
    return get(f"issues/{pr}/comments?since={since}&per_page=100", pages=True)


def visible(pr, comment, created, rows):
    found = False
    withdrawn = False
    for row in rows:
        if row["id"] < comment or row["user"]["id"] != OWNER_ID or row.get("performed_via_github_app"):
            continue
        require(owner(row["user"]) and row["issue_url"] == f"{API}/issues/{pr}"
                and isinstance(row["body"], str), "unreadable owner comment")
        if row["id"] == comment:
            found = word(row["body"]) == "/land" and row["created_at"] == row["updated_at"] == created
        elif word(row["body"]):
            withdrawn = True
    require(found, "original owner command missing or edited")
    if withdrawn:
        raise Stop("owner withdrew or replaced this command", "withdrawn")


def command(req):
    visible(req.pr, req.comment, req.created, comments(req.pr, req.created))
    check_transitions(req)


def read_ref(ref, repository=REPO):
    actual = get(f"git/ref/heads/{quote(ref, safe='/')}", repository)
    require(actual["ref"] == f"refs/heads/{ref}" and actual["object"]["type"] == "commit"
            and valid_commit_id(actual["object"]["sha"]), "invalid branch ref")
    return actual["object"]["sha"]


def expect_ref(ref, oid, repository=REPO):
    require(read_ref(ref, repository) == oid, "branch moved")


def target(pr, number):
    return (pr["number"] == number and pr["base"]["ref"] == "main"
            and pr["base"]["repo"]["id"] == REPO_ID and pr["base"]["repo"]["full_name"] == REPO)


def read_pr(number):
    pr = get(f"pulls/{number}")
    if pr.get("stack") and pr["base"]["ref"] != "main":
        raise Stop("the PR is not the lowest open PR of its GitHub stack", "stack")
    require(target(pr, number) and pr["state"] == "open",
            "expected an open PR targeting kitimark/mitos main")
    require(pr["draft"] is False, "GitHub cannot merge a draft PR")
    require(pr["head"]["repo"], "GitHub reports the PR source repository is unavailable")
    return pr


def current(req, head, previous=None):
    pr = read_pr(req.pr)
    require(pr["head"]["repo"]["full_name"] == req.repository and pr["head"]["ref"] == req.source, "PR source changed")
    expect_ref("main", req.base)
    if read_ref(req.source, req.repository) != head:
        raise Stop("the PR branch moved", "moved")
    if previous and pr["head"]["sha"] == previous != head:
        return False
    if pr["head"]["sha"] != head:
        raise Stop("the PR head moved", "moved")
    return True


class Stack(NamedTuple):
    number: int
    open_below: list
    open_above: list


def stack_of(pr):
    stacks = get(f"stacks?pull_request={pr}&per_page=100")
    require(isinstance(stacks, list) and len(stacks) <= 1, "unreadable PR stack")
    if not stacks:
        return None
    rows = stacks[0]["pull_requests"]
    numbers = [row["number"] for row in rows]
    require(numbers.count(pr) == 1, "unreadable PR stack")
    at = numbers.index(pr)
    require(all(row["state"] in ("open", "closed") for row in rows), "unreadable PR stack")
    def still_open(part):
        return [row["number"] for row in part if row["state"] == "open"]
    return Stack(stacks[0]["number"], still_open(rows[:at]), still_open(rows[at + 1:]))


def final_checks(req, head):
    command(req)
    current(req, head)
    stack = stack_of(req.pr)
    if stack and stack.open_below:
        raise Stop(f"PR #{stack.open_below[0]} below this PR in stack {stack.number} is still open", "stack")


def network_git(local, token, *args):
    env = {"PATH": os.environ["PATH"], "GH_TOKEN": token, "GIT_CONFIG_NOSYSTEM": "1",
           "GIT_CONFIG_GLOBAL": os.devnull, "GIT_TERMINAL_PROMPT": "0", "GIT_ALLOW_PROTOCOL": "https"}
    return subprocess.run(["git", local.git_dir, "-c", "core.hooksPath=/dev/null", "-c", "http.followRedirects=false",
                           "-c", "credential.helper=", "-c", "credential.helper=!gh auth git-credential", *args],
                          env=env, stdin=subprocess.DEVNULL, capture_output=True, text=True, check=True, timeout=120).stdout


def fetch(local, number):
    network_git(local, os.environ["GH_TOKEN"], "fetch", "--no-tags", "--no-recurse-submodules", WEB + ".git",
                "refs/heads/main:refs/heads/main", f"refs/pull/{number}/head:refs/heads/source")


GIT_ERROR_LIMIT = 500
GITHUB_TOKEN = re.compile(r"\b(?:gh[opsur]_|github_pat_)[A-Za-z0-9_]+")


def git_error(stderr, token):
    """Git's standard error as one line for the log: the push token and any other GitHub token
    redacted, every control character a space, its lines joined with " | ", at most
    GIT_ERROR_LIMIT characters. One line that a caller prefixes never starts with "::", so remote
    text cannot issue a workflow command."""
    text = stderr or ""
    if token:
        text = text.replace(token, "***")
    text = GITHUB_TOKEN.sub("***", text)
    lines = ["".join(c if c.isprintable() else " " for c in line).strip() for line in text.splitlines()]
    joined = " | ".join(line for line in lines if line)
    return (joined[:GIT_ERROR_LIMIT] + "...") if len(joined) > GIT_ERROR_LIMIT else joined


def publish(local, req, candidate, token):
    require(token, "Mitos App push token is missing")
    require(req.repository == REPO and req.source != "main" and candidate != req.head,
            "expected a rebased source in the Mitos App token's repository")
    current(req, req.head)
    command(req)
    ref = branch_ref(req.source)
    refspec = f"{candidate}:{ref}"
    try:
        output = network_git(local, token, "push", "--porcelain", "--no-follow-tags", f"--force-with-lease={ref}:{req.head}",
                             WEB + ".git", refspec)
    except subprocess.CalledProcessError as error:
        now = read_ref(req.source, req.repository)
        if now != req.head:
            raise Stop(f"the PR branch moved to {now} before Land's push, and the lease kept it", "moved") from error
        said = git_error(error.stderr, token) or "no message"
        raise Stop(f"Mitos App push failed (Git exit {error.returncode}: {said}). "
                   "Inspect the source before another command") from error
    rows = [line.split("\t") for line in output.splitlines() if "\t" in line]
    require(len(rows) == 1 and len(rows[0]) == 3 and rows[0][:2] == ["+", refspec],
            "Git did not report a forced update to the PR source")
    expect_ref(req.source, candidate, req.repository)
    print(f"Published PR {req.pr} from {req.head} to {candidate} on base {req.base}", flush=True)


def green(req):
    result = subprocess.run(["gh", "pr", "checks", str(req.pr), "--repo", REPO, "--required", "--json", "name,bucket,state"],
                            capture_output=True, text=True, timeout=30)
    if result.returncode and result.stderr.strip() in (
            f"no checks reported on the '{req.source}' branch", f"no required checks reported on the '{req.source}' branch"):
        return False
    result.check_returncode()
    checks = json.loads(result.stdout)
    for check in checks:
        if check["state"] == "ACTION_REQUIRED":
            continue
        if check["bucket"] not in ("pending", "pass", "skipping"):
            raise Stop("required check did not pass", "checks")
    return bool(checks) and all(check["state"] != "ACTION_REQUIRED" and check["bucket"] != "pending" for check in checks)


MERGE_BODY_LIMIT = 4096
MERGE_REQUEST = {"merge_method": "squash", "merge_action": "direct_merge", "bypass_rules": False}
RESULTS = ("pending", "merged", "enqueued", "failed")
UUID = re.compile(r"[0-9A-Fa-f]{8}(?:-[0-9A-Fa-f]{4}){3}-[0-9A-Fa-f]{12}")


def summary(line, prefix=""):
    print(prefix + line, flush=True)
    if "GITHUB_STEP_SUMMARY" in os.environ:
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as out:
            print(line + "\n", file=out)


MESSAGE_LIMIT = 8000
DROPPED_LINE = re.compile(r"claude\.ai/code/(session_|project/)|^\s*>?\s*Claude-Session:|^\s*<!-- claude-projects-attribution")


def squash_text(pr):
    title = " ".join(str(pr["title"]).split())
    lines = [line.rstrip() for line in str(pr["body"] or "").splitlines() if not DROPPED_LINE.search(line)]
    body = "\n".join(lines).strip()[:MESSAGE_LIMIT]
    return f"{title} (#{pr['number']})", body


def put_merge(req, head):
    title, message = squash_text(get(f"pulls/{req.pr}"))
    conn = http.client.HTTPSConnection("api.github.com", timeout=30)
    try:
        conn.request("PUT", f"/repos/{REPO}/pulls/{req.pr}/merge-async",
                     body=json.dumps({"sha": head, **MERGE_REQUEST, "commit_title": title, "commit_message": message}),
                     headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"], "User-Agent": "mitos-land",
                              "Content-Type": "application/json", "Accept": "application/vnd.github+json",
                              "X-GitHub-Api-Version": API_VERSION})
        reply = conn.getresponse()
        body = json.loads(reply.read(MERGE_BODY_LIMIT))
        return reply.status, body if isinstance(body, dict) else {}
    except (OSError, http.client.HTTPException, ValueError, RecursionError):
        return None, {}
    finally:
        conn.close()


def ours(details, head):
    return (isinstance(details, dict) and isinstance(details.get("uuid"), str)
            and UUID.fullmatch(details["uuid"]) is not None and details.get("expected_head_sha") == head
            and details.get("merge_method") == MERGE_REQUEST["merge_method"]
            and details.get("merge_action") == MERGE_REQUEST["merge_action"]
            and details.get("bypass_rules", False) is False)


def confirm_merged(req, head):
    pr = get(f"pulls/{req.pr}")
    require(target(pr, req.pr) and pr["head"]["repo"]["full_name"] == req.repository
            and pr["head"]["ref"] == req.source, "merge readback identity changed")
    if pr["state"] == "open" and pr["merged"] is False and pr["merged_at"] is None:
        return False
    sha = pr["merge_commit_sha"]
    require(pr["head"]["sha"] == head and pr["state"] == "closed" and pr["merged"] is True
            and timestamp(pr["merged_at"]) >= timestamp(req.created)
            and pr["base"]["sha"] == req.base and valid_commit_id(sha) and sha != req.base, "unconfirmed merged PR")
    main = read_ref("main")
    if sha != main:
        comparison = get(f"compare/{sha}...{main}?per_page=1")
        require(comparison["status"] == "ahead" and comparison["merge_base_commit"]["sha"] == sha,
                "merged commit not confirmed on main")
    print(f"GitHub confirms PR {req.pr} merged at {sha}", flush=True)
    return True


def refuse(req, head, what):
    if confirm_merged(req, head):
        return
    current(req, head)
    raise Stop(f"GitHub did not merge the PR ({what})", "refused")


def submit(req, head):
    for attempt in (1, 2, 3):
        if attempt > 1:
            sleep(2 * (attempt - 1))
            if confirm_merged(req, head):
                return None
            if not green(req):
                raise Stop("required checks are no longer green", "checks")
            final_checks(req, head)
        (Path(os.environ["RUNNER_TEMP"]) / "land-command" / "submitted").touch()
        status, body = put_merge(req, head)
        result = body.get("status") if body.get("status") in RESULTS else None
        print(f"Merge request {attempt}/3 for PR {req.pr} at {head}: HTTP {status or 'unknown'}, "
              f"{result or 'no readable result'}", flush=True)
        if status in (202, 409) and result == "pending":
            require(ours(body.get("details"), head), "a merge request with other options is pending for this PR")
            return body["details"]["uuid"]
        if status == 200 and result == "merged":
            return None
        if status is not None and status < 500:
            refuse(req, head, f"HTTP {status}")
            return None
    raise Stop("GitHub did not answer three merge requests")


def await_merge(req, head, uuid):
    print(f"Merge request {uuid} is pending for PR {req.pr} at {head}", flush=True)
    deadline = monotonic() + 5 * 60
    while True:
        result = get(f"pulls/{req.pr}/merge-async/{uuid}")
        status = result.get("status") if isinstance(result, dict) else None
        if status == "merged":
            return
        if status == "failed":
            refuse(req, head, "the merge request failed")
            return
        require(status == "pending", "unexpected merge request result")
        require(monotonic() < deadline, "the merge request was still pending after five minutes")
        sleep(5)


def land(req, head):
    uuid = submit(req, head)
    if uuid:
        await_merge(req, head, uuid)
    for attempt in (1, 2, 3):
        if confirm_merged(req, head):
            return
        if attempt < 3:
            sleep(5)
    raise Stop("GitHub reported the merge, but the PR still reads open")


def closing_issues(pr):
    query = """query($pr: Int!) {
      repository(owner:"kitimark", name:"mitos") {
        pullRequest(number:$pr) {
          closingIssuesReferences(first:100) {
            pageInfo { hasNextPage }
            nodes { number state repository { databaseId nameWithOwner } }
          }
        }
      }
    }"""
    try:
        result = subprocess.run(["gh", "api", "graphql", "-f", f"query={query}", "-F", f"pr={pr}"],
                                capture_output=True, text=True, check=True, timeout=30)
        refs = json.loads(result.stdout)["data"]["repository"]["pullRequest"]["closingIssuesReferences"]
        require(refs["pageInfo"]["hasNextPage"] is False, "more linked issues than one page")
        numbers = []
        for issue in refs["nodes"]:
            if (issue["repository"]["databaseId"], issue["repository"]["nameWithOwner"]) != (REPO_ID, REPO):
                continue
            require(positive(issue["number"]) and issue["state"] in ("OPEN", "CLOSED"), "unreadable linked issue")
            if issue["state"] == "OPEN":
                numbers.append(issue["number"])
        return numbers
    except Exception:
        return None


def issue_here(issue, number):
    return issue["number"] == number and issue["repository_url"] == API and issue.get("pull_request") is None


def close_issue(number):
    issue = get(f"issues/{number}")
    require(issue_here(issue, number), "unexpected issue")
    if issue["state"] != "open":
        print(f"Issue #{number} is already closed", flush=True)
        return
    result = subprocess.run(["gh", "api", "--hostname", "github.com", "--method", "PATCH",
                             "-H", f"X-GitHub-Api-Version: {API_VERSION}", f"repos/{REPO}/issues/{number}", "--input", "-"],
                            input=json.dumps({"state": "closed", "state_reason": "completed"}),
                            capture_output=True, text=True, timeout=30)
    require(result.returncode == 0, "issue close failed")
    issue = json.loads(result.stdout)
    require(issue_here(issue, number) and (issue["state"], issue["state_reason"]) == ("closed", "completed"),
            "issue close not confirmed")
    print(f"Closed issue #{number}", flush=True)


def close_linked(pr, numbers):
    if numbers is None:
        summary(f"Land merged PR {pr} but could not read the issues it closes. Close them by hand.", "::warning::")
        return
    for number in numbers:
        try:
            close_issue(number)
        except Exception:
            summary(f"Land merged PR {pr} but could not close issue #{number}. Close it by hand.", "::warning::")


def prepare(req, local):
    command(req)
    current(req, req.head)
    fetch(local, req.pr)
    require((local.tip("main"), local.tip("source")) == (req.base, req.head), "fetched tips changed")
    fork = git(local.git_dir, "merge-base", "--all", req.base, req.head)
    require(fork != req.head, "PR has no commits to land")
    head = req.head
    if fork != req.base:
        require(req.repository == REPO, "the Mitos installation token cannot publish a rebase to a fork")
        stack = stack_of(req.pr)
        if stack and (stack.open_below or stack.open_above):
            others = ", ".join(f"#{n}" for n in stack.open_below + stack.open_above)
            raise Stop(f"the PR is behind main and shares stack {stack.number} with open PR {others}", "stack")
        try:
            tree = git(local.git_dir, "merge-tree", "--write-tree", "--no-messages", req.base, req.head)
        except GitError:
            raise Stop("local Git merge of the PR into main conflicts", "rebase") from None
        require(re.fullmatch("[0-9a-f]{40}", tree) is not None, "unreadable merge tree")
        title, message = squash_text(get(f"pulls/{req.pr}"))
        head = git(local.git_dir, "commit-tree", tree, "-p", req.base, "-F", "-", input_text=f"{title}\n\n{message}\n")
    require(head != req.base and git(local.git_dir, "rev-parse", f"{head}^{{tree}}") != git(local.git_dir, "rev-parse", f"{req.base}^{{tree}}"),
            "the PR changes nothing against main")
    return head


def merge(req, head):
    deadline = monotonic() + 35 * 60
    while monotonic() < deadline:
        command(req)
        if current(req, head, previous=req.head) and green(req):
            issues = closing_issues(req.pr)
            final_checks(req, head)
            land(req, head)
            close_linked(req.pr, issues)
            return
        sleep(20)
    raise Stop("timed out waiting for exact PR CI", "checks")


def main(phase):
    token = os.environ.pop("LAND_PUSH_TOKEN", None)
    state = Path(os.environ["RUNNER_TEMP"]) / "land-command"
    repo = state / "git"
    request = state / "request.json"
    if phase == "prepare":
        event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
        req = authorization(os.environ, event)
        state.mkdir(mode=0o700)
        git("init", "--bare", "--quiet", "--template=", repo)
        local = LocalGit(repo)
        head = prepare(req, local)
        git(local.git_dir, "update-ref", "refs/heads/candidate", head)
        request.write_text(json.dumps(asdict(req)))
        with open(os.environ["GITHUB_OUTPUT"], "a") as out:
            print("push=" + ("true" if head != req.head else "false"), file=out)
        return
    req = Request(**json.loads(request.read_text()))
    local = LocalGit(repo)
    head = local.tip("candidate")
    if phase == "publish":
        publish(local, req, head, token)
    elif phase == "merge":
        merge(req, head)
    else:
        raise Stop("unknown Land phase")


def run(phase):
    try:
        main(phase)
    except Exception as error:
        reason = str(error) if isinstance(error, Stop) else "Land could not complete this step"
        summary(f"Land {phase} stopped: {reason}. Inspect this run and the PR state.")
        notice = error.notice if isinstance(error, Stop) and error.notice else phase
        (Path(os.environ["RUNNER_TEMP"]) / "land-command-failure").write_text(notice)
        raise SystemExit(1) from None


if __name__ == "__main__":
    run(sys.argv[1])
