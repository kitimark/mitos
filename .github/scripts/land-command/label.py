"""Show the `landing` label on the PRs that an unfinished /land covers.

The label is display only: Land never reads it, and a failure here is a warning. `mark` runs on
/land and `hold` on /hold, both outside the Land queue. `unmark` runs after the Land job ends."""
import json
import os
import re
import subprocess
import sys
from datetime import timedelta
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import land

LABEL = "landing"
RUNS = "actions/workflows/land-command.yml/runs?event=issue_comment&per_page=100"


def covered(order, last, running):
    """The PRs that a live /land covers. `order` is the open PRs of one stack, bottom-up, `last` maps
    a PR to its latest owner command (comment ID, word), and `running` holds the comment IDs whose
    Land run is unfinished. A /land is live while its run is unfinished and no PR it covers has a
    later owner command, and it covers its own PR and every open PR below it."""
    out = set()
    for at, pr in enumerate(order):
        comment, said = last.get(pr, (0, None))
        if said == "/land" and comment in running and all(
                last[below][0] < comment for below in order[:at] if below in last):
            out.update(order[:at + 1])
    return out


def latest_command(pr, created):
    """The latest exact, unedited owner command on the PR in the day before `created` or since."""
    day_before = (land.timestamp(created) - timedelta(days=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
    said = [row for row in land.comments(pr, day_before)
            if land.owner(row["user"]) and not row.get("performed_via_github_app")
            and row["created_at"] == row["updated_at"] and land.word(row["body"])]
    return max(said, key=lambda row: row["id"], default=None)


def open_stack(pr):
    """The open PRs of the PR's stack, bottom-up, with the PR itself."""
    stack = land.stack_of(pr)
    return [*stack.open_below, pr, *stack.open_above] if stack else [pr]


def still_covered(order, created, later_only):
    """The PRs of `order` that another run's live /land covers. The run of a command is the first one
    for its PR created at or after the comment. With `later_only`, only runs after this one count, so
    of two runs that end together, the later one always clears the label."""
    if not order:
        return set()
    rows = {pr: row for pr in order if (row := latest_command(pr, created))}
    runs = land.get(RUNS)["workflow_runs"]
    running = set()
    for pr, row in rows.items():
        own = [run for run in runs if run["display_title"] == f"Land PR {pr}"
               and land.timestamp(run["created_at"]) >= land.timestamp(row["created_at"])]
        run = min(own, key=lambda run: run["run_number"], default=None)
        this = int(os.environ["GITHUB_RUN_NUMBER"])
        if run and run["status"] != "completed" and (
                run["run_number"] > this if later_only else run["run_number"] != this):
            running.add(row["id"])
    return covered(order, {pr: (row["id"], land.word(row["body"])) for pr, row in rows.items()}, running)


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


def warn(pr, action):
    land.summary(f"Could not {action} the {LABEL} label on PR #{pr}. This does not affect the merge.", "::warning::")


def clear(prs, created, later_only):
    """Remove the label from each PR, unless it is open and another live /land still covers it."""
    kept = {}
    for pr in prs:
        try:
            order = tuple(open_stack(pr)) if land.get(f"pulls/{pr}")["state"] == "open" else ()
            if order not in kept:
                kept[order] = still_covered(order, created, later_only)
            if pr in kept[order]:
                print(f"PR {pr} keeps the label: another /land covers it", flush=True)
                continue
            write("DELETE", f"issues/{pr}/labels/{LABEL}")
            print(f"PR {pr}: label removed", flush=True)
        except Exception:
            warn(pr, "remove")


def mark(pr, comment):
    order = open_stack(pr)
    prs = order[:order.index(pr) + 1]
    # Written before the first label, so unmark clears a partly marked stack too.
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        print("prs=" + ",".join(map(str, prs)), file=out)
    for number in prs:
        try:
            write("POST", f"issues/{number}/labels", {"labels": [LABEL]})
            print(f"PR {number}: label added", flush=True)
        except Exception:
            warn(number, "add")
    # A command that came while the labels went on may have cleared them too early.
    if any((row := latest_command(number, comment["created_at"])) and row["id"] > comment["id"] for number in prs):
        clear(prs, comment["created_at"], later_only=False)


def main(phase):
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    try:
        pr = land.owner_event(os.environ, event, "/hold" if phase == "hold" else "/land")
    except land.Stop:
        print("Not an exact owner command, so no label changes", flush=True)
        return
    comment = event["comment"]
    if phase == "mark":
        mark(pr, comment)
    elif phase == "unmark":
        marked = os.environ.get("MARKED", "")
        land.require(re.fullmatch(r"([1-9][0-9]*(,[1-9][0-9]*)*)?", marked), "invalid PR list")
        clear([int(n) for n in marked.split(",")] if marked else [pr], comment["created_at"], later_only=True)
    elif phase == "hold":
        clear(open_stack(pr), comment["created_at"], later_only=False)
    else:
        raise land.Stop("unknown label phase")


def run(phase):
    try:
        main(phase)
    except Exception as error:
        reason = str(error) if isinstance(error, land.Stop) else type(error).__name__
        land.summary(f"The {LABEL} label was not updated ({reason}). This does not affect the merge.", "::warning::")


if __name__ == "__main__":
    run(sys.argv[1])
