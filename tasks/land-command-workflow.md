# Land a pull request on the owner's command

goal: A new native owner `/land` on a Mitos PR targeting main updates the source if behind, waits for GitHub's required checks and requests a normal rebase merge for the candidate SHA.
touches: README.md, docs/process.md, .claude/hooks/pr-state.sh, .claude/hooks/pr-state.test.sh, .github/workflows/land-command.yml, .github/workflows/land-one-shot.yml, .github/scripts/land-command/land.py, .github/scripts/land-command/test_land.py, .github/scripts/land-once/land.py, .github/scripts/land-once/test_land.py, gate/land-command-test.sh, gate/land-native-one-shot-test.sh, labs/land-native/README.md, tasks/land-command-workflow.md, ops/runs/2026-12-05/land-command-workflow-builder-1.json
checks: bash gate/land-command-test.sh, workflow pins, pre-PR review and PR CI.

## Operation

Post `/land` as the personal repository owner. GitHub queues eligible jobs in the order they reach the concurrency group, up to 100 pending. Concurrent deliveries can arrive out of comment order. An original comment starts one job on the trusted default branch. A queued job binds its source to branch activity preceding the comment and uses current main when its turn starts. A visible later `/hold` or `/land` stops the earlier request at its next command read.

Land rebases a behind Mitos branch locally. It uses the existing updater App with contents write on Mitos for the push leased to the original source SHA. This push triggers ordinary PR CI. A missing App credential or refused push stops the job. A contributor must rebase a behind fork in its own repository. An up-to-date source needs no App token. A conflict, branch movement, failed check or expired wait stops that job.

GitHub enforces protections at submission. The merge API compares the candidate SHA. A retarget, main update or hold after the final reads can race the merge. After an ambiguous write, inspect the PR and the Actions log before issuing another command.

On a merge error, Land records the attempt, HTTP status, GitHub request ID and a recognized API message when available. It checks the PR for a confirmed merge before deciding whether to stop. Only HTTP 500, 502, 503 or 504 with a single canonical decimal Content-Length from 1 to 4,096 bytes, no Transfer-Encoding and the full declared body permits another submission. Other framing, including chunked and close-delimited responses, gets readback only. After a two- or four-second wait it rechecks the open PR, live refs, required checks and owner command. Three submissions is the limit. A lost response or an invalid success receipt stops automatic submission even if the PR still looks open.

GitHub does not close the issues a PR links when the job's token merges it. After a confirmed merge, Land closes each open issue of this repository that GitHub lists as closed by the PR, as completed. When Land cannot read that list or close an issue, the run still succeeds, and a warning in its log and summary names what to close by hand. [Design](land-close-linked-issues.md)

For an actionable failure, look for a Land comment on the PR with the Actions run link and next step. The same guidance goes in the job summary before the comment attempt. A stopped runner, unavailable GitHub or unreadable command history can prevent delivery.
