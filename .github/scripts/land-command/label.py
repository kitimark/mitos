"""Show whether the PRs that an unfinished /land covers wait for their turn (`landing:queue`) or have it
(`landing:now`), and the `conflict` label on a PR whose code conflict stopped Land.

The labels are display only: Land never reads them, and a failure here is a warning. `mark` runs on
/land and `hold` on /hold, both outside the Land queue. `now` is a step of the Land job, because only
that job knows when its turn starts. `unmark` runs after the Land job ends.
`pushed` runs on a push to a PR that has the `conflict` label (land-conflict.yml)."""
import json
import os
import re
import subprocess
import sys
import tempfile
from datetime import timedelta
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import land

NOW = "landing:now"
QUEUE = "landing:queue"
CONFLICT = "conflict"
RUNS = "actions/workflows/land-command.yml/runs?event={}&per_page=100"


def covered(order, last, unfinished):
    """The PRs that a live /land covers. `order` is the open PRs of one stack, bottom-up, `last` maps
    a PR to its latest owner command (key, word), and `unfinished` holds the keys of the commands
    whose Land job has not ended. A /land is live while that job is unfinished and no PR it covers has a
    later owner command, and it covers its own PR and every open PR below it."""
    out = set()
    for at, pr in enumerate(order):
        comment, said = last.get(pr, (0, None))
        if said == "/land" and comment in unfinished and all(
                last[below][0] < comment for below in order[:at] if below in last):
            out.update(order[:at + 1])
    return out


def key(row):
    """Names one command, a comment or a review, and orders the commands. Only comments share one order of
    IDs, so the time comes first."""
    return row["created_at"], row.get("review", False), row["id"]


def latest_command(pr, created):
    """The latest exact, unedited owner command on the PR in the day before `created` or since."""
    day_before = (land.timestamp(created) - timedelta(days=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
    said = [row for row in land.spoken(pr, day_before)
            if row["created_at"] >= day_before and land.owner(row["user"]) and not row.get("performed_via_github_app")
            and row["created_at"] == row["updated_at"] and land.word(row["body"])]
    return max(said, key=key, default=None)


def open_stack(pr):
    """The open PRs of the PR's stack, bottom-up, with the PR itself."""
    stack = land.stack_of(pr)
    return [*stack.open_below, pr, *stack.open_above] if stack else [pr]


def wanted(order, last, waiting, running):
    """The label of each PR of `order` that a live /land covers. `waiting` and `running` hold the
    keys of the commands whose Land job has not started and has started. A running job wins over a waiting one."""
    now = covered(order, last, running)
    return {pr: NOW if pr in now else QUEUE for pr in covered(order, last, waiting | running)}


def land_job(run):
    """Whether the Land job of the run waits, runs or has ended: "waiting", "running" or "ended"."""
    jobs = land.get(f"actions/runs/{run}/jobs?per_page=100")["jobs"]
    status = next(job["status"] for job in jobs if job["name"] == "land")
    return {"in_progress": "running", "completed": "ended"}.get(status, "waiting")


def run_of(pr, command):
    """The run that a command started: the first one for its PR created at or after the comment, or the
    one whose title names the review."""
    review = command.get("review", False)
    title = re.compile(f"Land PR {pr}" + (f" review {command['id']}( /land)?( /hold)?" if review else ""))
    runs = land.get(RUNS.format("workflow_run" if review else "issue_comment"))["workflow_runs"]
    own = [run for run in runs if title.fullmatch(run["display_title"])
           and land.timestamp(run["created_at"]) >= land.timestamp(command["created_at"])]
    return min(own, key=lambda run: run["run_number"], default=None)


def current_labels(order, comment, phase):
    """The landing label that each covered PR of `order` should have now. This run's own Land job
    runs in phase `now` and has ended in `unmark`."""
    rows = {pr: row for pr in order if (row := latest_command(pr, comment["created_at"]))}
    jobs = {"waiting": set(), "running": set(), "ended": set()}
    for pr, row in rows.items():
        if land.word(row["body"]) != "/land":
            continue
        if key(row) == key(comment):
            job = {"now": "running", "unmark": "ended"}.get(phase) or land_job(os.environ["GITHUB_RUN_ID"])
        else:
            run = run_of(pr, row)
            job = land_job(run["id"]) if run and run["status"] != "completed" else "ended"
        jobs[job].add(key(row))
    last = {pr: (key(row), land.word(row["body"])) for pr, row in rows.items()}
    return wanted(order, last, jobs["waiting"], jobs["running"])


def write(method, path, body=None):
    """One label write. Both writes are idempotent, so a failed one is tried again."""
    args = ["gh", "api", "--hostname", "github.com", "--method", method, "--silent", f"repos/{land.REPO}/{path}"]
    for attempt in (1, 2, 3):
        if attempt > 1:
            land.sleep(2 * (attempt - 1))
        try:
            result = subprocess.run(args + (["--input", "-"] if body else []), input=json.dumps(body) if body else None,
                                    capture_output=True, text=True, timeout=30)
        except subprocess.TimeoutExpired:
            continue
        # The label is already absent.
        if result.returncode == 0 or (method == "DELETE" and "(HTTP 404)" in result.stderr):
            return
    raise land.Stop(f"GitHub did not confirm {method} {path}")


def warn(pr, action, name="landing"):
    land.summary(f"Could not {action} the {name} label on PR #{pr}. This does not affect the merge.", "::warning::")


def show(pr, name):
    """Leave only the landing label `name` on the PR, or none."""
    if name:
        write("POST", f"issues/{pr}/labels", {"labels": [name]})
    for other in (QUEUE, NOW):
        if other != name:
            write("DELETE", f"issues/{pr}/labels/{other}")
    print(f"PR {pr}: {name or 'no landing label'}", flush=True)


def settle(prs, comment, phase):
    """Give each PR the landing label it should have, and none if it is closed or no live /land covers
    it. Then read again until nothing changed, because a turn that starts or ends, or another command,
    can make a label old while it is written. Returns the PRs that a live /land covers."""
    shown, failed = {}, set()
    for _ in range(3):
        labels, changed = {}, False
        for pr in prs:
            if pr in failed:
                continue
            try:
                if pr not in labels:
                    order = open_stack(pr) if land.get(f"pulls/{pr}")["state"] == "open" else []
                    found = current_labels(order, comment, phase)
                    labels.update({number: found.get(number) for number in {pr, *order}})
                if pr not in shown or shown[pr] != labels[pr]:
                    shown[pr], changed = labels[pr], True
                    show(pr, labels[pr])
            except Exception:
                failed.add(pr)
                warn(pr, "update")
        if not changed:
            break
    return {pr for pr, name in shown.items() if name}


def merges_cleanly(pr):
    """Whether the PR's current head merges into main without a conflict, by the merge that Land makes
    for a PR behind main. Only Git objects are read, and no code of the PR runs."""
    for attempt in (1, 2, 3):
        if attempt > 1:
            land.sleep(2 * (attempt - 1))
        with tempfile.TemporaryDirectory() as tmp:
            land.git("init", "--bare", "--quiet", "--template=", tmp)
            local = land.LocalGit(tmp)
            land.fetch(local, [pr])
            # refs/pull/<n>/head can lag behind a push.
            if local.tip(f"source-{pr}") != land.get(f"pulls/{pr}")["head"]["sha"]:
                continue
            try:
                land.git(local.git_dir, "merge-tree", "--write-tree", "--no-messages", "main", f"source-{pr}")
            except land.GitError:
                return False
            return True
    raise land.Stop("the PR head did not settle")


def pushed(pr):
    """After a push, remove the conflict label if the new head no longer conflicts with main."""
    try:
        if merges_cleanly(pr):
            write("DELETE", f"issues/{pr}/labels/{CONFLICT}")
            print(f"PR {pr}: {CONFLICT} label removed", flush=True)
        else:
            print(f"PR {pr} still conflicts with main", flush=True)
    except Exception:
        warn(pr, "check", CONFLICT)


def conflicted(pr, head):
    """Mark the PR whose conflict stopped Land at `head`. A push since then may have fixed it before
    the label was there for land-conflict.yml to see, so a moved head is checked here."""
    try:
        if land.get(f"pulls/{pr}")["state"] != "open":
            return
        write("POST", f"issues/{pr}/labels", {"labels": [CONFLICT]})
        print(f"PR {pr}: {CONFLICT} label added", flush=True)
        moved = land.get(f"pulls/{pr}")["head"]["sha"] != head
    except Exception:
        warn(pr, "add", CONFLICT)
        return
    if moved:
        pushed(pr)


def scope(order, pr):
    """The PRs that a /land on `pr` covers: the PR and every open PR below it in its stack."""
    return order[:order.index(pr) + 1]


def mark(pr, comment):
    order = open_stack(pr)
    prs = scope(order, pr)
    # Written before the first label, so unmark clears a partly marked stack too.
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        print("prs=" + ",".join(map(str, prs)), file=out)
    settle(prs, comment, "mark")
    # Land checks the whole stack again, so an earlier conflict no longer counts.
    for number in order:
        try:
            write("DELETE", f"issues/{number}/labels/{CONFLICT}")
        except Exception:
            warn(number, "remove", CONFLICT)


def main(phase):
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    if phase == "pushed":
        land.require(event["repository"]["id"] == land.REPO_ID and event["action"] == "synchronize"
                     and land.positive(event["number"]), "unexpected workflow invocation")
        pushed(event["number"])
        return
    try:
        pr, comment = land.owner_command(os.environ, event, "/hold" if phase == "hold" else "/land")
    except land.Stop:
        if not (phase == "unmark" and "workflow_run" in event and os.environ.get("MARKED")):
            print("Not an exact owner command, so no label changes", flush=True)
            return
        # The review was a command when `mark` read it and has been edited since. Its labels still go.
        pr, comment = None, {"id": 0, "created_at": event["workflow_run"]["created_at"]}
    if phase == "mark":
        mark(pr, comment)
    elif phase == "now":
        settle(scope(open_stack(pr), pr), comment, phase)
    elif phase == "unmark":
        marked = os.environ.get("MARKED", "")
        land.require(re.fullmatch(r"([1-9][0-9]*(,[1-9][0-9]*)*)?", marked), "invalid PR list")
        conflict = os.environ.get("CONFLICT", "")
        land.require(re.fullmatch(r"([1-9][0-9]*:[0-9a-f]{40})?", conflict), "invalid conflict")
        covers = settle([int(n) for n in marked.split(",")] if marked else scope(open_stack(pr), pr), comment, phase)
        if conflict:
            number, head = conflict.split(":")
            # Another /land that waits on this PR checks it again.
            if int(number) not in covers:
                conflicted(int(number), head)
    elif phase == "hold":
        settle(open_stack(pr), comment, phase)
    else:
        raise land.Stop("unknown label phase")


def run(phase):
    try:
        main(phase)
    except Exception as error:
        reason = str(error) if isinstance(error, land.Stop) else type(error).__name__
        land.summary(f"The {CONFLICT if phase == 'pushed' else 'landing'} label was not updated ({reason}). This does not affect the merge.", "::warning::")


if __name__ == "__main__":
    run(sys.argv[1])
