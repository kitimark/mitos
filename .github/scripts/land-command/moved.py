"""Cancel a /land that still waits for its turn once a PR it covers has new commits.

Land would reject that command at its turn, because every branch it covers must be unchanged since
the comment (`unchanged_since` in land.py). This job applies the same rule at the push, so the owner
can post /land again at once. It never cancels a Land job that has started: killing one could leave
auto-merge enabled, and a running Land sees the push itself. If this job fails, Land rejects the
command at its turn.

It ignores the pushes of Land itself. Such a push always comes from a running Land, and GitHub can
report that job as waiting for minutes after it started, so this job cancelled the landing that had
just pushed (#1607, #1612, #1618 and #1620)."""
import json
import os
import sys
from pathlib import Path
from urllib.parse import quote

sys.path.insert(0, str(Path(__file__).resolve().parent))
import label
import land
import report


# mitos-pr-updater[bot], the App that only land-command.yml holds the key of. GitHub sets the sender of
# an event from the credentials of the push, so no commit, branch or PR text can imitate it.
LAND_PUSHER = 353694240


def stale(order, moved, pushed_at, commands):
    """The PRs whose /land a push to `moved` makes stale. `order` is the open PRs of one stack,
    bottom-up, and `commands` maps a PR to its latest owner command (time, word). A /land covers its
    own PR and every open PR below it, and it is stale if the push did not come before it."""
    return [pr for pr in order[order.index(moved):]
            if pr in commands and commands[pr][1] == "/land" and commands[pr][0] <= pushed_at]


def last_push(repository, source, after):
    """When the branch last changed. GitHub can list the push of this event late, so read again until
    it is there. A newer push can hide it, so the last read counts either way."""
    ref = land.branch_ref(source)
    for attempt in (1, 2, 3, 4):
        if attempt > 1:
            land.sleep(2 * (attempt - 1))
        rows = land.get(f"activity?ref={quote(ref, safe='')}&direction=desc&per_page=1", repository)
        land.require(len(rows) == 1 and rows[0]["ref"] == ref, "GitHub did not identify the last update of the source branch")
        if rows[0]["after"] == after:
            break
    return rows[0]["timestamp"]


def cancel(run):
    """Cancel the workflow run and wait until its Land job has ended."""
    try:
        label.write("POST", f"actions/runs/{run}/cancel")
    except land.Stop:
        pass  # A run that is already cancelled or over refuses. The job state below decides.
    for attempt in range(20):
        if attempt:
            land.sleep(3)
        if label.land_job(run) == "ended":
            return
    raise land.Stop(f"GitHub did not confirm that run {run} was cancelled")


def notify(pr, command, run):
    """The comment that Land posts when it stops because the branch changed."""
    rows = land.comments(pr, command["created_at"])
    try:
        land.visible(pr, command["id"], command["created_at"], rows)
    except land.Stop:
        return  # The owner has already withdrawn or replaced the command.
    if not report.posted(rows, run):
        report.post(pr, report.text(run, "moved") + "\n\n" + report.marker(run))


def moved(number, after):
    pull = land.get(f"pulls/{number}")
    if pull["state"] != "open":
        return
    repository, source, _ = land.source_of(pull)
    at = last_push(repository, source, after)
    order = label.open_stack(number)
    rows = {pr: row for pr in order[order.index(number):] if (row := label.latest_command(pr, at))}
    commands = {pr: (land.timestamp(row["created_at"]), land.word(row["body"])) for pr, row in rows.items()}
    for pr in stale(order, number, land.timestamp(at), commands):
        try:
            run = label.run_of(land.get(label.RUNS)["workflow_runs"], pr, rows[pr])
            if run is None or label.land_job(run["id"]) != "waiting":
                print(f"PR {pr}: no /land waits, so nothing to cancel", flush=True)
                continue
            cancel(run["id"])
            land.summary(f"Cancelled the waiting /land on PR #{pr}, because PR #{number} has new commits.")
            label.settle(label.scope(order, pr), rows[pr], "unmark")
            notify(pr, rows[pr], run["id"])
        except Exception as error:
            reason = str(error) if isinstance(error, land.Stop) else type(error).__name__
            land.summary(f"The waiting /land on PR #{pr} was not fully cancelled ({reason}). "
                         "Land rejects it at its turn.", "::warning::")


def main():
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    land.require(event["repository"]["id"] == land.REPO_ID and event["action"] == "synchronize"
                 and land.positive(event["number"]) and land.valid_commit_id(event["after"]),
                 "unexpected workflow invocation")
    if event["sender"]["id"] == LAND_PUSHER:
        print(f"Land itself pushed PR {event['number']}, so nothing to cancel", flush=True)
        return
    moved(event["number"], event["after"])


if __name__ == "__main__":
    main()
