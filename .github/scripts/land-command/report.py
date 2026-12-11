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
    "rebase": "The PR could not be merged into main locally. Resolve the conflicts with main and try again.",
    "mint": "GitHub could not mint the source-push token. Check the trusted updater configuration.",
    "publish": "Land could not confirm the source push. Inspect the branch and run before trying again.",
    "checks": "Required checks failed or did not finish. Inspect the checks on the current PR head.",
    "merge": "Land could not verify the merge conditions. Check the PR state, branch tips and required checks.",
    "refused": "GitHub did not merge the PR. The PR page shows what blocks it. If it shows nothing, the Actions run has GitHub's answer to Land.",
    "moved": "The PR's branch changed after /land, so Land did not merge it. Check the new head, then post /land again.",
    "stack": "This PR is in a GitHub stack with other open PRs. Land lands a stack one PR at a time from the bottom, and it cannot rebase a stack. Post /land on the lowest open PR. If main has moved ahead of the stack, rebase the whole stack first, for example with the Rebase stack button.",
    "unknown": "The merge outcome could not be confirmed. Check the PR and main before taking further action.",
}


def post(pr, body):
    subprocess.run(["gh", "api", "--hostname", "github.com", "--method", "POST", "--silent",
                    f"repos/{land.REPO}/issues/{pr}/comments", "--input", "-"],
                   input=json.dumps({"body": body}), capture_output=True, text=True, check=True, timeout=30)


def report():
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    try:
        pr = land.owner_event(os.environ, event)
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
    if attempted and reason not in ("moved", "refused"):
        reason = "unknown"
    advice = ADVICE[reason]
    url = f"{land.WEB}/actions/runs/{run}/attempts/1"
    land.summary(f"Land stopped. {advice} [Actions run]({url})")
    marker = f"<!-- mitos-land-failure-{run} -->"
    comment = event["comment"]
    try:
        rows = land.comments(pr, comment["created_at"])
        try:
            land.visible(pr, comment["id"], comment["created_at"], rows)
        except land.Stop as error:
            if error.notice != "withdrawn" or not attempted:
                return
        if any(row["user"]["id"] == 41898282 and row["user"]["type"] == "Bot"
               and row["user"]["login"] == "github-actions[bot]" and row["body"].endswith(marker) for row in rows):
            return
        try:
            (root / "land-command-notice-attempted").touch(exist_ok=False)
        except FileExistsError:
            return
        post(pr, f"Land stopped. {advice} [Actions run]({url})\n\n{marker}")
    except Exception as error:
        status = re.search(r"\(HTTP ([1-5][0-9][0-9])\)", getattr(error, "stderr", None) or "")
        land.summary(f"PR notification could not be confirmed{f' (HTTP {status[1]})' if status else ''}. "
                     "See the original failure and next action above.")


if __name__ == "__main__":
    report()
