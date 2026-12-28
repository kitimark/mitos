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
from random import uniform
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
READ_ATTEMPTS = 6
DEFAULT_ATTEMPTS = 4
READ_BACKOFF = 2
# How long after a review its run may end. GitHub usually takes seconds, because the run has no job to do.
REVIEW_DELAY = timedelta(minutes=10)


class Stop(RuntimeError):
    def __init__(self, message, notice=None):
        super().__init__(message)
        self.notice = notice


class Retry(Stop):
    """GitHub failed a merge request while every planned head, main and the stack read back
    unchanged and nothing merged. Land may ask once more after the checks settle."""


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
    stack: int = 0
    below: tuple = ()
    above: tuple = ()
    review: bool = False


def scope(req):
    """The PRs one /land merges, bottom-up: the open PRs below the commanded PR in its GitHub stack,
    then the commanded PR. Each is (number, branch, head at the command)."""
    return [tuple(member) for member in req.below] + [(req.pr, req.source, req.head)]


def members(req):
    """Every open PR of the stack, bottom-up: the scope, then the open PRs above it."""
    return scope(req) + [tuple(member) for member in req.above]


def bases(req):
    """The base branch each open PR must target: main for the lowest, else the branch of the open
    PR below it."""
    out, below = {}, "main"
    for number, source, _ in members(req):
        out[number] = below
        below = source
    return out


def merged_prefix(flags):
    """How many PRs of a scope GitHub merged, given whether each reads merged, bottom-up. A stack
    merge lands a prefix, so a merged PR above an unmerged one is no outcome Land accepts."""
    count = 0
    while count < len(flags) and flags[count]:
        count += 1
    require(not any(flags[count:]), "GitHub reports a stack PR merged above an unmerged one")
    return count


def owner_event(env, event, expected="/land"):
    repo, issue, comment = event["repository"], event["issue"], event["comment"]
    pr = issue["number"]
    require(env["GITHUB_REPOSITORY"] == repo["full_name"] == REPO and repo["id"] == REPO_ID
            and owner(repo["owner"]) and env["GITHUB_EVENT_NAME"] == "issue_comment" and event["action"] == "created"
            and env["GITHUB_REF"] == "refs/heads/main"
            and env["GITHUB_RUN_ATTEMPT"] == "1" and env["GITHUB_ACTOR_ID"] == str(OWNER_ID)
            and env["GITHUB_ACTOR"] == "kitimark" and owner(event["sender"]), "unexpected workflow invocation")
    require(positive(pr) and issue["state"] == "open" and issue["pull_request"]["url"] == f"{API}/pulls/{pr}"
            and positive(comment["id"]) and owner(comment["user"]) and word(comment["body"]) == expected
            and comment.get("performed_via_github_app") is None and comment["created_at"] == comment["updated_at"]
            and timestamp(comment["created_at"]) <= datetime.now(timezone.utc),
            f"expected a fresh original owner {expected} on this PR")
    return pr


REVIEW_RUN = re.compile(r"Land PR ([1-9][0-9]{0,9}) review ([1-9][0-9]{0,19})(?: /land)?(?: /hold)?")


def review_event(env, event, expected="/land"):
    """The PR and the owner's review that a completed run of land-review.yml points to. The PR's own
    copy of that workflow ran, so its title is only a pointer: GitHub sets the run's event, actor,
    branch and time, and everything about the review is read again here."""
    repo, run = event["repository"], event["workflow_run"]
    title = REVIEW_RUN.fullmatch(run["display_title"])
    require(env["GITHUB_REPOSITORY"] == repo["full_name"] == REPO and repo["id"] == REPO_ID
            and env["GITHUB_EVENT_NAME"] == "workflow_run" and event["action"] == "completed"
            and env["GITHUB_REF"] == "refs/heads/main" and env["GITHUB_RUN_ATTEMPT"] == "1"
            and run["event"] == "pull_request_review" and run["run_attempt"] == 1
            and run["path"] == ".github/workflows/land-review.yml"
            and owner(run["actor"]) and owner(run["triggering_actor"]) and title, "unexpected workflow invocation")
    pr, review = int(title[1]), int(title[2])
    head = get(f"pulls/{pr}")["head"]
    require(head["repo"] and (head["repo"]["full_name"], head["ref"]) == (run["head_repository"]["full_name"], run["head_branch"]),
            "the review run belongs to another branch")
    for attempt in range(DEFAULT_ATTEMPTS):  # GitHub can list a new review late.
        if attempt:
            sleep(READ_BACKOFF * 2 ** (attempt - 1))
        row = next((row for row in pull_history(pr, run["created_at"])[1] if row["id"] == review), None)
        if row:
            break
    # One review starts one landing: the submission starts one run of that file. The bound on the run's end
    # refuses a title that names an earlier review, and a branch that ends its run hours later.
    require(row and owner(row["user"]) and word(row["body"]) == expected and row["created_at"] == row["updated_at"]
            and abs(timestamp(run["updated_at"]) - timestamp(row["created_at"])) <= REVIEW_DELAY,
            f"expected a fresh original owner {expected} in the review of this PR")
    return pr, row


def owner_command(env, event, expected="/land"):
    """The PR and the owner's command, a comment or a review in the same shape, that started this run."""
    if "workflow_run" in event:
        return review_event(env, event, expected)
    return owner_event(env, event, expected), event["comment"]


def source_of(pull):
    repository = pull["head"]["repo"]["full_name"]
    require(re.fullmatch(r"[a-zA-Z0-9_-]+/[a-zA-Z0-9_.-]+", repository) and repository.split("/")[1] not in (".", ".."), "invalid GitHub source repository")
    source = pull["head"]["ref"]
    branch_ref(source)
    require((repository.casefold(), source) != (REPO, "main"), "Mitos main cannot be a source")
    require(valid_commit_id(pull["head"]["sha"]), "invalid PR head")
    return repository, source, pull["head"]["sha"]


def unchanged_since(repository, source, head, created):
    ref = branch_ref(source)
    activity_rows = get(f"activity?ref={quote(ref, safe='')}&direction=desc&per_page=1", repository)
    require(len(activity_rows) == 1, "GitHub did not identify the last update of the source branch")
    activity = activity_rows[0]
    if not (activity["ref"] == ref and activity["after"] == head
            and timestamp(activity["timestamp"]) < timestamp(created)):
        raise Stop("the PR branch changed at or after /land", "moved")


def authorization(env, event):
    pr, comment = owner_command(env, event)
    pull = read_pr(pr, None)
    repository, source, head = source_of(pull)
    base = read_ref("main")
    number, below, above = 0, [], []
    stack = stack_of(pr)
    if pull.get("stack") and stack is None:
        raise Stop("GitHub marks the PR as stacked but lists no stack for it", "stack")
    if stack:
        number, below, above = stack.number, stack.open_below, stack.open_above
    chain = [read_pr(n, None) if n != pr else pull for n in below + [pr] + above]
    rows = [(n, *source_of(p)) for n, p in zip(below + [pr] + above, chain)]
    if len(rows) > 1 and any(row[1] != REPO for row in rows):
        raise Stop("a stack with a PR from another repository cannot be merged by Land", "stack")
    expected = "main"
    for (n, _, branch, _), p in zip(rows, chain):
        if len(rows) == 1:
            require(target(p, n), "expected an open PR targeting kitimark/mitos main")
        elif p["base"]["ref"] != expected:
            raise Stop(f"PR #{n} targets {p['base']['ref']}, not {expected}, in stack {number}", "stack")
        expected = branch
    for n, repo, branch, sha in rows[:len(below) + 1]:
        unchanged_since(repo, branch, sha, comment["created_at"])
    for n, p in zip(below, chain):
        if any(DROPPED_LINE.search(line) for line in str(p["body"] or "").splitlines()):
            raise Stop(f"PR #{n} has a session or project link in its body", "message")
    member = lambda row: (row[0], row[2], row[3])
    return Request(pr, repository, source, head, base, comment["created_at"], comment["id"], number,
                   tuple(member(row) for row in rows[:len(below)]), tuple(member(row) for row in rows[len(below) + 1:]),
                   comment.get("review", False))


def get(path, repository=REPO, *, pages=False):
    args = ["gh", "api", "--hostname", "github.com", "--method", "GET", "-H", "Cache-Control: no-cache"]
    if pages:
        args.extend(["--paginate", "--slurp"])
    data = read([*args, f"repos/{repository}/{path}"], "GET " + path.partition("?")[0])
    return [row for page in data for row in page] if pages else data


def read(args, what):
    """The JSON answer of one gh call that only reads, tried again when it fails."""
    for attempt in range(1, READ_ATTEMPTS + 1):
        try:
            result = subprocess.run(args, capture_output=True, text=True, timeout=60)
        except subprocess.TimeoutExpired:
            reason = "timed out after 60s"
            transient = True
        else:
            if result.returncode == 0:
                data = json.loads(result.stdout)
                if attempt > 1:
                    print(f"{what} recovered on attempt {attempt}", flush=True)
                return data
            # gh reports both "HTTP 503" and "message (HTTP 503)". Never log the response body.
            status = re.search(r"\bHTTP ([1-5][0-9]{2})\b", result.stderr or result.stdout)
            code = int(status[1]) if status else None
            reason = f"HTTP {code}" if code else f"gh exit {result.returncode}"
            transient = code in (408, 429) or (code is not None and code >= 500)

        failure = f"{what} attempt {attempt} failed ({reason})"
        if attempt >= (READ_ATTEMPTS if transient else DEFAULT_ATTEMPTS):
            print(failure, flush=True)
            raise Stop(f"GitHub state could not be read ({what.removeprefix('GET ')}, {attempt} attempts): {reason}")
        delay = READ_BACKOFF * 2 ** (attempt - 1) * uniform(0.8, 1.2)
        print(f"{failure}, retrying in {delay:.2f}s", flush=True)
        sleep(delay)


def pull_history(pr, since):
    """Whether the PR changed its target or open state since a time, and the owner's submitted reviews
    as comment rows. Only GraphQL shows that a review was edited. A person's draft review can be edited
    before it is submitted, so only a later edit counts. A review that was edited or dismissed never has
    `updated_at` equal to `created_at`, like an edited comment."""
    query = """query($pr: Int!, $since: DateTime!) {
      repository(owner:"kitimark", name:"mitos") {
        pullRequest(number:$pr) {
          timelineItems(first:1, since:$since, itemTypes:[
            BASE_REF_CHANGED_EVENT, AUTOMATIC_BASE_CHANGE_SUCCEEDED_EVENT, CLOSED_EVENT, REOPENED_EVENT
          ]) { nodes { __typename } }
          reviews(last:100, author:"kitimark") { nodes {
            databaseId state body submittedAt lastEditedAt
            author { __typename login ... on User { databaseId } }
          } }
        }
      }
    }"""
    answer = read(["gh", "api", "graphql", "-f", f"query={query}", "-F", f"pr={pr}", "-f", f"since={since}"],
                  f"history of PR #{pr}")["data"]["repository"]["pullRequest"]
    reviews = []
    for row in answer["reviews"]["nodes"]:
        at, edited, author = row["submittedAt"], row["lastEditedAt"], row["author"]
        if not at or author["__typename"] != "User":
            continue
        updated = None if row["state"] == "DISMISSED" else max(at, edited or at)
        reviews.append({"id": row["databaseId"], "review": True, "body": row["body"], "created_at": at, "updated_at": updated,
                        "user": {"id": author["databaseId"], "type": "User", "login": author["login"]},
                        "issue_url": f"{API}/issues/{pr}"})
    return answer["timelineItems"]["nodes"], reviews


def comments(pr, created):
    since = (timestamp(created) - timedelta(seconds=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
    return get(f"issues/{pr}/comments?since={since}&per_page=100", pages=True)


def spoken(pr, created):
    """The PR's comments since a time, and every review of the owner, as rows of one shape."""
    return comments(pr, created) + pull_history(pr, created)[1]


def visible(pr, comment, created, rows, own=True, review=False):
    """Stop unless the command, a comment or a review, is there unedited and no later comment or review
    of the owner is a command. Comments have IDs in order. A review has IDs of its own, so against one
    the time decides, and two commands in the same second withdraw each other."""
    found = not own
    withdrawn = False
    for row in rows:
        reviewed = row.get("review", False)
        if row["user"]["id"] != OWNER_ID or row.get("performed_via_github_app"):
            continue
        if row["created_at"] < created if review or reviewed else row["id"] < comment:
            continue
        require(owner(row["user"]) and row["issue_url"] == f"{API}/issues/{pr}"
                and isinstance(row["body"], str), "unreadable owner comment")
        if (row["id"], reviewed) == (comment, review):
            found = word(row["body"]) == "/land" and row["created_at"] == row["updated_at"] == created
        elif word(row["body"]):
            withdrawn = True
    require(found, "original owner command missing or edited")
    if withdrawn:
        raise Stop("owner withdrew or replaced this command", "withdrawn")


def command(req):
    changed = []
    for number, _, _ in scope(req):
        rows = comments(number, req.created)
        transitions, reviews = pull_history(number, req.created)
        visible(number, req.comment, req.created, rows + reviews, own=number == req.pr, review=req.review)
        if transitions:
            changed.append(number)
    require(not changed, f"PR #{changed and changed[0]} target or open state changed since /land")


def read_ref(ref, repository=REPO):
    actual = get(f"git/ref/heads/{quote(ref, safe='/')}", repository)
    require(actual["ref"] == f"refs/heads/{ref}" and actual["object"]["type"] == "commit"
            and valid_commit_id(actual["object"]["sha"]), "invalid branch ref")
    return actual["object"]["sha"]


def expect_ref(ref, oid, repository=REPO):
    require(read_ref(ref, repository) == oid, "branch moved")


def target(pr, number, base="main"):
    return (pr["number"] == number and (base is None or pr["base"]["ref"] == base)
            and pr["base"]["repo"]["id"] == REPO_ID and pr["base"]["repo"]["full_name"] == REPO)


def read_pr(number, base="main"):
    """An open, non-draft PR of this repository. With a base, it must target that branch: main, or
    the branch of the open PR below it in its stack."""
    pr = get(f"pulls/{number}")
    if base is not None and pr["base"]["ref"] != base and pr.get("stack"):
        raise Stop(f"PR #{number} now targets {pr['base']['ref']}, not {base}", "stack")
    require(target(pr, number, base) and pr["state"] == "open",
            f"expected PR #{number} open and targeting kitimark/mitos {base or 'main or a stack branch'}")
    require(pr["draft"] is False, "GitHub cannot merge a draft PR")
    require(pr["head"]["repo"], "GitHub reports the PR source repository is unavailable")
    return pr


def current(req, heads, previous=False):
    """Every PR named in heads is open, targets its planned base, and its branch and PR head are at
    heads[n], with main still at the planned base. With previous, a PR whose head still reads as the
    head at the command while its branch is at heads[n] is not yet current: GitHub has not caught up
    with Land's push."""
    caught_up = True
    target_of = bases(req)
    for number, source, old in members(req):
        if number not in heads:
            continue
        pr = read_pr(number, target_of[number])
        require(pr["head"]["repo"]["full_name"] == req.repository and pr["head"]["ref"] == source, "PR source changed")
        if number == req.pr:
            if not req.stack and pr["auto_merge"] is not None:
                raise Stop("auto-merge is already enabled on this PR", "auto" if lands_own(pr["auto_merge"]) else "foreign")
            expect_ref("main", req.base)
        head = heads[number]
        if read_ref(source, req.repository) != head:
            raise Stop("the PR branch moved", "moved")
        if previous and pr["head"]["sha"] == old != head:
            caught_up = False
            continue
        if pr["head"]["sha"] != head:
            raise Stop("the PR head moved", "moved")
    return caught_up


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
    require(numbers.count(pr) == 1 and len(set(numbers)) == len(numbers) and all(positive(n) for n in numbers),
            "unreadable PR stack")
    at = numbers.index(pr)
    require(all(row["state"] in ("open", "closed") for row in rows), "unreadable PR stack")
    def still_open(part):
        return [row["number"] for row in part if row["state"] == "open"]
    require(positive(stacks[0]["number"]), "invalid stack number")
    return Stack(stacks[0]["number"], still_open(rows[:at]), still_open(rows[at + 1:]))


def final_checks(req, heads):
    command(req)
    current(req, heads)
    stack = stack_of(req.pr)
    below = stack.open_below if stack else []
    planned = [number for number, _, _ in req.below]
    if below != planned or (stack.number if stack else 0) != req.stack:
        named = ", ".join(f"#{n}" for n in below) or "none"
        raise Stop(f"the open PRs below this PR in its stack changed since /land (now {named})", "stack")


def network_git(local, token, *args):
    env = {"PATH": os.environ["PATH"], "GH_TOKEN": token, "GIT_CONFIG_NOSYSTEM": "1",
           "GIT_CONFIG_GLOBAL": os.devnull, "GIT_TERMINAL_PROMPT": "0", "GIT_ALLOW_PROTOCOL": "https"}
    return subprocess.run(["git", local.git_dir, "-c", "core.hooksPath=/dev/null", "-c", "http.followRedirects=false",
                           "-c", "credential.helper=", "-c", "credential.helper=!gh auth git-credential", *args],
                          env=env, stdin=subprocess.DEVNULL, capture_output=True, text=True, check=True, timeout=120).stdout


def fetch(local, numbers):
    network_git(local, os.environ["GH_TOKEN"], "fetch", "--no-tags", "--no-recurse-submodules", WEB + ".git",
                "refs/heads/main:refs/heads/main", *(f"refs/pull/{n}/head:refs/heads/source-{n}" for n in numbers))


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


def publish(local, req, candidates, token):
    """Push every replayed branch of the stack in one atomic push, each leased to its head at the
    command, then read each one back."""
    require(token, "Mitos App push token is missing")
    changed = [(n, source, head, candidates[n]) for n, source, head in members(req) if candidates.get(n, head) != head]
    require(req.repository == REPO and changed and all(source != "main" for _, source, _, _ in changed),
            "expected a rebased source in the Mitos App token's repository")
    current(req, {n: head for n, _, head in members(req)})
    command(req)
    leases = [f"--force-with-lease={branch_ref(source)}:{head}" for _, source, head, _ in changed]
    refspecs = [f"{candidate}:{branch_ref(source)}" for _, source, _, candidate in changed]
    try:
        output = network_git(local, token, "push", "--porcelain", "--no-follow-tags", "--atomic", *leases,
                             WEB + ".git", *refspecs)
    except subprocess.CalledProcessError as error:
        for n, source, head, _ in changed:
            now = read_ref(source, req.repository)
            if now != head:
                raise Stop(f"the branch of PR #{n} moved to {now} before Land's push, and the lease kept it", "moved") from error
        said = git_error(error.stderr, token) or "no message"
        raise Stop(f"Mitos App push failed (Git exit {error.returncode}: {said}). "
                   "Inspect the source before another command") from error
    rows = [line.split("\t") for line in output.splitlines() if "\t" in line]
    require(len(rows) == len(refspecs) and all(len(row) == 3 and row[0] == "+" for row in rows)
            and sorted(row[1] for row in rows) == sorted(refspecs),
            "Git did not report a forced update to the PR source")
    for n, source, head, candidate in changed:
        pushed(n, source, head, candidate, req.repository)
        print(f"Published PR {n} from {head} to {candidate} on base {req.base}", flush=True)


def pushed(number, source, head, candidate, repository):
    """Git reported the forced update, but GitHub's ref API can still answer with the head before
    it for a moment (#1302's first /land). Read the branch again while it shows that old head, and
    stop on any other commit."""
    for attempt in range(DEFAULT_ATTEMPTS):
        if attempt:
            sleep(READ_BACKOFF * 2 ** (attempt - 1))
        now = read_ref(source, repository)
        if now == candidate:
            return
        if now != head:
            break
    raise Stop(f"the branch of PR #{number} reads {now}, not Land's push {candidate}")


CI_RUNS = "actions/workflows/ci.yml/runs?event=pull_request&head_sha={}&per_page=100"
ACTIVE = ("queued", "in_progress", "waiting", "requested", "pending")


def ci_runs(number):
    """The ci runs on the PR's head, oldest first. A push that moves both a stacked PR and the
    branch it targets sends the PR two synchronize events, so its head gets two ci runs, and the newer
    one cancels the older (cancel-superseded in ci.yml)."""
    head = get(f"pulls/{number}")["head"]["sha"]
    require(valid_commit_id(head), "invalid PR head")
    runs = get(CI_RUNS.format(head))
    rows = runs.get("workflow_runs") if isinstance(runs, dict) else None
    require(isinstance(rows, list) and runs.get("total_count") == len(rows) <= 100
            and all(isinstance(run, dict) and run.get("head_sha") == head
                    and run.get("status") in ACTIVE + ("completed",) and positive(run.get("id"))
                    for run in rows), "unreadable ci runs")
    return sorted(rows, key=lambda run: run["id"])


def settled(runs):
    return not any(run["status"] in ACTIVE for run in runs)


def ci_settled(number):
    """Every ci run on the PR's head has finished. GitHub's merge check reads the newer run, while the
    check rollup shows only the gate that exists, so a newer run that has not reached its gate job is
    invisible there (stack 1296: "Required status check gate is expected")."""
    return settled(ci_runs(number))


def newest_gate_passed(runs):
    """The gate job of the newest of several ci runs on one head passed. A cancelled older run leaves
    a red gate on the head, and GitHub judges the newer run."""
    if len(runs) < 2:
        return False
    answer = get(f"actions/runs/{runs[-1]['id']}/jobs?per_page=100")
    jobs = answer.get("jobs") if isinstance(answer, dict) else None
    require(isinstance(jobs, list) and answer.get("total_count") == len(jobs) <= 100
            and all(isinstance(job, dict) for job in jobs), "unreadable ci jobs")
    return [job.get("conclusion") for job in jobs if job.get("name") == "gate"] == ["success"]


def checks_passed(number, source):
    result = subprocess.run(["gh", "pr", "checks", str(number), "--repo", REPO, "--required", "--json", "name,bucket,state"],
                            capture_output=True, text=True, timeout=30)
    if result.returncode and result.stderr.strip() in (
            f"no checks reported on the '{source}' branch", f"no required checks reported on the '{source}' branch"):
        return False
    if result.returncode == 8:  # gh pr checks has a distinct pending exit code.
        return False
    if result.returncode and (result.returncode != 1 or not result.stdout.strip()):
        result.check_returncode()
    checks = json.loads(result.stdout)
    overruled = False
    for check in checks:
        if check["state"] == "ACTION_REQUIRED":
            continue
        if check["bucket"] not in ("pending", "pass", "skipping"):
            if check["name"] == "gate":
                runs = ci_runs(number)
                if not settled(runs):
                    return False
                if newest_gate_passed(runs):
                    overruled = True
                    continue
            raise Stop(f"a required check of PR #{number} did not pass", "checks")
    if not (bool(checks) and all(check["state"] != "ACTION_REQUIRED" and check["bucket"] != "pending" for check in checks)):
        return False
    if not overruled:
        result.check_returncode()
    return True


def green_one(number, source):
    return checks_passed(number, source) and ci_settled(number)


def green(req):
    """Required checks pass at the current head of every PR the command merges."""
    return all([green_one(number, source) for number, source, _ in scope(req)])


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


def merged_commit(req, number, source, head, single):
    """The merge commit of one scoped PR, or None while it reads open."""
    pr = get(f"pulls/{number}")
    require(target(pr, number, "main" if single else None) and pr["head"]["repo"]["full_name"] == req.repository
            and pr["head"]["ref"] == source, "merge readback identity changed")
    if pr["state"] == "open" and pr["merged"] is False and pr["merged_at"] is None:
        return None
    sha = pr["merge_commit_sha"]
    require(pr["head"]["sha"] == head and pr["state"] == "closed" and pr["merged"] is True
            and timestamp(pr["merged_at"]) >= timestamp(req.created)
            and (not single or pr["base"]["sha"] == req.base) and valid_commit_id(sha) and sha != req.base,
            "unconfirmed merged PR")
    return sha


def on_main(older, newer):
    comparison = get(f"compare/{older}...{newer}?per_page=1")
    require(comparison["status"] == "ahead" and comparison["merge_base_commit"]["sha"] == older,
            "merged commit not confirmed on main")


def merged_count(req, heads):
    """How many PRs of the scope GitHub reads as merged, bottom-up, each at its planned head, with
    their merge commits on main in stack order."""
    planned = scope(req)
    shas = [merged_commit(req, n, source, heads[n], len(planned) == 1) for n, source, _ in planned]
    count = merged_prefix([sha is not None for sha in shas])
    if count:
        main = read_ref("main")
        for older, newer in zip(shas[:count], shas[1:count] + [main]):
            if older != newer:
                on_main(older, newer)
    for (n, _, _), sha in zip(planned[:count], shas):
        print(f"GitHub confirms PR {n} merged at {sha}", flush=True)
    return count


def partial(req, count):
    planned = [n for n, _, _ in scope(req)]
    merged = ", ".join(f"#{n}" for n in planned[:count])
    rest = ", ".join(f"#{n}" for n in planned[count:])
    return Stop(f"GitHub merged {merged} but not {rest}", "partial")


def confirm_merged(req, heads):
    count = merged_count(req, heads)
    if 0 < count < len(scope(req)):
        raise partial(req, count)
    return count > 0


def refuse(req, heads, what, retry=False):
    if confirm_merged(req, heads):
        return
    current(req, heads)
    raise (Retry if retry else Stop)(f"GitHub did not merge the PR ({what})", "refused")


def submit(req, heads):
    head = heads[req.pr]
    for attempt in (1, 2, 3):
        if attempt > 1:
            sleep(2 * (attempt - 1))
            if confirm_merged(req, heads):
                return None
            if not green(req):
                raise Stop("required checks are no longer green", "checks")
            final_checks(req, heads)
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
            refuse(req, heads, f"HTTP {status}")
            return None
    raise Stop("GitHub did not answer three merge requests")


def await_merge(req, heads, uuid):
    print(f"Merge request {uuid} is pending for PR {req.pr} at {heads[req.pr]}", flush=True)
    deadline = monotonic() + 5 * 60
    while True:
        result = get(f"pulls/{req.pr}/merge-async/{uuid}")
        status = result.get("status") if isinstance(result, dict) else None
        if status == "merged":
            return
        if status == "failed":
            refuse(req, heads, "the merge request failed", retry=True)
            return
        require(status == "pending", "unexpected merge request result")
        require(monotonic() < deadline, "the merge request was still pending after five minutes")
        sleep(5)


def settle(req, heads):
    """Wait, up to ten minutes, until the commands, heads and stack are unchanged and every
    scoped PR is green with no ci run still going, as before the first request."""
    deadline = monotonic() + 10 * 60
    while True:
        command(req)
        if current(req, heads) and green(req):
            final_checks(req, heads)
            return
        if monotonic() >= deadline:
            raise Stop("the checks did not settle within ten minutes after GitHub failed the merge request", "refused")
        sleep(20)


def land(req, heads):
    for attempt in (1, 2):
        try:
            uuid = submit(req, heads)
            if uuid:
                await_merge(req, heads, uuid)
            break
        except Retry:
            if attempt == 2:
                raise
            print("GitHub failed the merge request with every planned head unchanged. "
                  "Land waits for the checks to settle and asks once more.", flush=True)
            settle(req, heads)
    count = 0
    for attempt in (1, 2, 3):
        count = merged_count(req, heads)
        if count == len(scope(req)):
            return
        if attempt < 3:
            sleep(5)
    if count:
        raise partial(req, count)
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
    """The head Land merges for each open PR of the stack. A PR keeps its head while the PR below it
    keeps its own and its branch already contains that PR's head (main for the lowest). From the
    first PR that does not, Land replays each PR's own changes, its diff from where it left the PR
    below, as one commit on the replayed PR below, as GitHub's Rebase stack would."""
    command(req)
    clear_leftover(req)
    current(req, {n: head for n, _, head in members(req)})
    fetch(local, [n for n, _, _ in members(req)])
    require(local.tip("main") == req.base and all(local.tip(f"source-{n}") == head for n, _, head in members(req)),
            "fetched tips changed")
    candidates = {}
    old_below, new_below = req.base, req.base
    for n, _, head in members(req):
        fork = git(local.git_dir, "merge-base", old_below, head)
        require(fork != head, f"PR #{n} has no commits to land")
        if new_below == old_below and fork == old_below:
            candidate = head
        else:
            require(req.repository == REPO, "the Mitos installation token cannot publish a rebase to a fork")
            explicit = [] if old_below == req.base else [f"--merge-base={fork}"]
            try:
                tree = git(local.git_dir, "merge-tree", "--write-tree", "--no-messages", *explicit, new_below, head)
            except GitError:
                # label.py marks the PR that conflicts, at this head.
                with open(os.environ["GITHUB_OUTPUT"], "a") as out:
                    print(f"conflict={n}:{head}", file=out)
                raise Stop("local Git merge of the PR into main conflicts" if len(members(req)) == 1
                           else f"local Git merge of PR #{n} onto its new base conflicts", "rebase") from None
            require(re.fullmatch("[0-9a-f]{40}", tree) is not None, "unreadable merge tree")
            title, message = squash_text(get(f"pulls/{n}"))
            candidate = git(local.git_dir, "commit-tree", tree, "-p", new_below, "-F", "-", input_text=f"{title}\n\n{message}\n")
        require(git(local.git_dir, "rev-parse", f"{candidate}^{{tree}}") != git(local.git_dir, "rev-parse", f"{new_below}^{{tree}}"),
                "the PR changes nothing against main" if n == members(req)[0][0] else f"PR #{n} changes nothing against the PR below it")
        candidates[n] = candidate
        old_below, new_below = head, candidate
    return candidates


def change_auto_merge(node, candidate=None):
    """One mutation. The caller reconciles ambiguous outcomes with a fresh PR read."""
    values = {"pullRequestId": node, "includeStack": False}
    if candidate is None:
        action = "disablePullRequestAutoMerge"
        kind = "DisablePullRequestAutoMergeInput"
    else:
        action = "enablePullRequestAutoMerge"
        kind = "EnablePullRequestAutoMergeInput"
        title, message = squash_text(candidate)
        values.update(expectedHeadOid=candidate["head"]["sha"], mergeMethod="SQUASH",
                      commitHeadline=title, commitBody=message)
    query = f"mutation($input: {kind}!) {{ {action}(input: $input) {{ pullRequest {{ id }} }} }}"
    payload = {"query": query, "variables": {"input": values}}
    result = subprocess.run(["gh", "api", "graphql", "--input", "-"], input=json.dumps(payload),
                            capture_output=True, text=True, timeout=30)
    require(result.returncode == 0, f"GitHub did not confirm {action}")
    answer = json.loads(result.stdout)
    require(not answer.get("errors") and answer["data"][action]["pullRequest"]["id"] == node,
            f"unconfirmed {action}")


def lands_own(auto):
    """Whether GitHub says that this auto-merge request came from a workflow's own token, with Land's
    merge method. Land is the only workflow here that enables auto-merge."""
    actor = auto["enabled_by"] or {}
    return (auto.get("merge_method"), actor.get("id"), actor.get("login")) == ("squash", 41898282, "github-actions[bot]")


def land_auto_request(pull, node):
    require(pull["node_id"] == node, "auto-merge PR identity changed")
    auto = pull["auto_merge"]
    if auto is None:
        return False
    require(lands_own(auto), "auto-merge was replaced")
    return True


def clear_leftover(req):
    """Turn off the auto-merge that an earlier landing left on, for every open PR of the stack, and read
    back that it is off. A landing that was cancelled or lost its runner leaves its request on, and that
    request holds no approval for the heads of this command. Land jobs run one at a time, so no other
    landing still needs it. Anyone else's request stays, and current() then refuses a standalone PR."""
    for number, _, _ in members(req):
        pull = read_pr(number, None)
        if pull["auto_merge"] is None or not lands_own(pull["auto_merge"]):
            continue
        try:
            change_auto_merge(pull["node_id"])
        except Exception:
            print("No confirmation of auto-merge cancellation, checking the PR", flush=True)
        try:
            pull = get(f"pulls/{number}")
            still_on = pull["auto_merge"] is not None and lands_own(pull["auto_merge"])
        except Exception:
            raise Stop(f"could not confirm that the auto-merge an earlier landing left on PR #{number} is off", "auto") from None
        if pull["merged"]:
            raise Stop(f"PR #{number} merged through the auto-merge an earlier landing left on", "leftover")
        if still_on:
            raise Stop(f"the auto-merge an earlier landing left on PR #{number} is still on", "auto")
        print(f"Turned off the auto-merge an earlier landing left on PR #{number}", flush=True)


def auto_merged(req, pull):
    if not pull["merged"]:
        return False
    # Land stops on a later push, but GitHub can merge a head whose checks are green before Land reads it.
    repository, source, head = source_of(pull)
    require((repository, source) == (req.repository, req.source)
            and confirm_merged(req, {req.pr: head}), "unconfirmed auto-merge")
    summary(f"GitHub auto-merged PR #{req.pr} at head {head}")
    return True


def cancel_auto_merge(req, node):
    """Do not disable a manual request. A merge may have won the race with cancellation."""
    pull = get(f"pulls/{req.pr}")
    if auto_merged(req, pull):
        return True
    if land_auto_request(pull, node):
        try:
            change_auto_merge(node)
        except (Stop, subprocess.TimeoutExpired, ValueError, KeyError):
            print("No confirmation of auto-merge cancellation, checking the PR", flush=True)
        pull = get(f"pulls/{req.pr}")
        if auto_merged(req, pull):
            return True
        require(not land_auto_request(pull, node), "auto-merge still enabled")
        print(f"Disabled auto-merge on PR #{req.pr}", flush=True)
    return False


def auto_merge(req, heads, deadline):
    """Hold the Land queue until GitHub merges or Land withdraws its standalone request."""
    require(not req.stack and not req.below and not req.above, "expected a standalone PR")
    pull = read_pr(req.pr)
    node = pull["node_id"]
    require(node and pull["auto_merge"] is None and not pull.get("stack")
            and source_of(pull) == (req.repository, req.source, heads[req.pr]), "PR changed before auto-merge")
    final_checks(req, heads)
    if monotonic() >= deadline:
        raise Stop("timed out before enabling auto-merge", "timeout")
    try:
        try:
            change_auto_merge(node, pull)
        except (Stop, subprocess.TimeoutExpired, ValueError, KeyError):
            # A lost response must not cause a second submission. CI can also finish between
            # our checks and the mutation, making the PR immediately mergeable instead.
            state = get(f"pulls/{req.pr}")
            if auto_merged(req, state):
                return
            if not land_auto_request(state, node):
                if green(req):
                    final_checks(req, heads)
                    land(req, heads)
                    return
                raise Stop("GitHub did not enable auto-merge", "refused") from None
        print(f"Waiting for GitHub to auto-merge PR #{req.pr}", flush=True)
        while True:
            state = get(f"pulls/{req.pr}")
            if auto_merged(req, state):
                return
            require(land_auto_request(state, node), "auto-merge was disabled")
            require(target(state, req.pr) and state["state"] == "open" and state["draft"] is False
                    and source_of(state)[:2] == (req.repository, req.source), "auto-merge PR changed")
            # The branch, because the PR can still show the head before Land's own push.
            if read_ref(req.source, req.repository) != heads[req.pr]:
                raise Stop("the PR branch moved while auto-merge was enabled", "moved")
            command(req)
            require(not state.get("stack") and stack_of(req.pr) is None, "PR joined a stack")
            expect_ref("main", req.base)
            checks_passed(req.pr, req.source)  # A failed required check raises, green still needs merge readback.
            remaining = deadline - monotonic()
            if remaining <= 0:
                raise Stop("timed out waiting for GitHub auto-merge", "timeout")
            sleep(min(30, remaining))
    except Exception:
        try:
            if cancel_auto_merge(req, node):
                return
        except Exception:
            raise Stop("could not confirm cancellation, check auto-merge on the PR", "auto") from None
        raise


# How long Land waits for the checks. A stack of 11 PRs starts 21 ci runs, which took 69 minutes on the
# 20 jobs GitHub runs at once (stack 1562). The land job's timeout-minutes leaves 30 more for the rest.
WAIT_MINUTES = 90


def merge(req, candidates):
    heads = {n: candidates[n] for n, _, _ in scope(req)}
    deadline = monotonic() + WAIT_MINUTES * 60
    while monotonic() < deadline:
        command(req)
        if not current(req, heads, previous=True):
            sleep(20)
            continue
        if not req.stack and not checks_passed(req.pr, req.source):
            issues = closing_issues(req.pr)
            auto_merge(req, heads, deadline)
            close_linked(req.pr, issues)
            return
        if green(req):
            issues = {n: closing_issues(n) for n in heads}
            final_checks(req, heads)
            land(req, heads)
            for n in heads:
                close_linked(n, issues[n])
            if len(heads) > 1:
                summary(f"Land merged stack {req.stack} up to PR {req.pr}: " + ", ".join(f"#{n}" for n in heads))
            return
        sleep(20)
    raise Stop("timed out waiting for exact PR CI", "timeout")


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
        if len(members(req)) > 1:
            summary(f"Land PR {req.pr} of stack {req.stack}: merges " + ", ".join(f"#{n}" for n, _, _ in scope(req))
                    + (", replays " + ", ".join(f"#{n}" for n, _, _ in req.above) if req.above else ""))
        candidates = prepare(req, local)
        for n, candidate in candidates.items():
            git(local.git_dir, "update-ref", f"refs/heads/candidate-{n}", candidate)
        request.write_text(json.dumps(asdict(req)))
        with open(os.environ["GITHUB_OUTPUT"], "a") as out:
            print("push=" + ("true" if any(candidates[n] != head for n, _, head in members(req)) else "false"), file=out)
        return
    req = Request(**json.loads(request.read_text()))
    local = LocalGit(repo)
    candidates = {n: local.tip(f"candidate-{n}") for n, _, _ in members(req)}
    if phase == "publish":
        publish(local, req, candidates, token)
    elif phase == "merge":
        merge(req, candidates)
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
