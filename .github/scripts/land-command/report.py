import json
import os
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import land


ADVICE = {
    "prepare": "Candidate preparation failed. Check the source branch and PR target before trying again.",
    "rebase": "The PR could not be merged into main locally. Resolve the conflicts with main and try again. For a stack, rebase the whole stack, for example with the Rebase stack button.",
    "mint": "GitHub could not mint the source-push token. Check the trusted updater configuration.",
    "publish": "Land could not confirm the source push. Inspect the branch and run before trying again.",
    "checks": "Required checks failed or did not finish. Inspect the checks on the current PR head.",
    "timeout": f"Land timed out: it waited {land.WAIT_MINUTES} minutes and the PR was still not ready to merge. The checks may still be running. Once they pass, post /land again.",
    "merge": "Land could not verify the merge conditions. Check the PR state, branch tips and required checks.",
    "refused": "GitHub did not merge the PR. The PR page shows what blocks it. If it shows nothing, the Actions run has GitHub's answer to Land.",
    "moved": "The PR's branch changed after /land, so Land did not merge it. Check the new head, then post /land again.",
    "stack": "Land merges this PR together with the open PRs below it in its GitHub stack, and it stopped because the stack is not in a shape it can merge: each open PR must target the open PR below it (main for the lowest), come from this repository, and keep the same PRs below it until the merge. Check the stack, then post /land again.",
    "message": "A PR below this one in its stack has a session or project link in its body, and a stack merge could copy it into main. Remove the line from that PR's body, then post /land again.",
    "partial": "GitHub merged only the lower PRs of the stack. The Actions run names which. Check them on main, then post /land again on the same PR to merge the rest.",
    "auto": "Auto-merge may still be enabled. Check the PR, and the other open PRs of its stack if it has one, and disable auto-merge manually if it should stop.",
    "foreign": "Auto-merge is already on for this PR, and Land leaves a request alone that it did not make. Disable auto-merge on the PR, then post /land again.",
    "leftover": "GitHub merged a PR through the auto-merge that an earlier landing left on, before Land could turn it off. The Actions run names the PR. Check it on main and close its linked issues by hand. If this PR is still open, post /land again.",
    "unknown": "The merge outcome could not be confirmed. Check the PR and main before taking further action.",
}


def post(pr, body):
    subprocess.run(["gh", "api", "--hostname", "github.com", "--method", "POST", "--silent",
                    f"repos/{land.REPO}/issues/{pr}/comments", "--input", "-"],
                   input=json.dumps({"body": body}), capture_output=True, text=True, check=True, timeout=30)


def text(run, reason):
    return f"Land stopped. {ADVICE[reason]} [Actions run]({land.WEB}/actions/runs/{run}/attempts/1)"


def marker(run):
    return f"<!-- mitos-land-failure-{run} -->"


def posted(rows, run):
    """Whether the comments hold the notice about this run."""
    return any(row["user"]["id"] == 41898282 and row["user"]["type"] == "Bot"
               and row["user"]["login"] == "github-actions[bot]" and row["body"].endswith(marker(run)) for row in rows)


def report():
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    try:
        pr, comment = land.owner_command(os.environ, event)
    except (land.Stop, KeyError, TypeError, ValueError):
        return
    run = os.environ["GITHUB_RUN_ID"]
    land.require(re.fullmatch(r"[1-9][0-9]{0,19}", run), "invalid run ID")
    root = Path(os.environ["RUNNER_TEMP"])
    attempted = (root / "land-command" / "submitted").is_file()
    failure = root / "land-command-failure"
    reason = "mint" if os.getenv("MINT_OUTCOME") == "failure" else "prepare"
    if failure.is_file():
        reason = failure.read_text()
    if reason == "withdrawn" and not attempted:
        return
    if attempted and reason not in ("moved", "refused", "partial"):
        reason = "unknown"
    land.summary(text(run, reason))
    try:
        rows = land.spoken(pr, comment["created_at"])
        try:
            land.visible(pr, comment["id"], comment["created_at"], rows, review=comment.get("review", False))
        except land.Stop as error:
            if error.notice != "withdrawn" or (not attempted and reason not in ("auto", "leftover")):
                return
        if posted(rows, run):
            return
        try:
            (root / "land-command-notice-attempted").touch(exist_ok=False)
        except FileExistsError:
            return
        post(pr, text(run, reason) + "\n\n" + marker(run))
    except Exception as error:
        status = re.search(r"\(HTTP ([1-5][0-9][0-9])\)", getattr(error, "stderr", None) or "")
        land.summary(f"PR notification could not be confirmed{f' (HTTP {status[1]})' if status else ''}. "
                     "See the original failure and next action above.")


if __name__ == "__main__":
    report()
