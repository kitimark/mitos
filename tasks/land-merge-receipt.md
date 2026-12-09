# Recover a Land merge receipt and report a terminal failure

goal: Give the owner a reliable account of a failed merge and a next action on the triggering PR.
touches: .github/scripts/land-command/land.py, .github/scripts/land-command/report.py, .github/scripts/land-command/test_land.py, .github/workflows/land-command.yml, gate/MitosGate/Workflow/LandCommandPins.lean, gate/workflow-pins-check.py, tasks/land-command-workflow.md, tasks/land-merge-receipt.md, ops/runs/2026-12-05/land-merge-receipt-builder-1.json
checks: gate/land-command-test.sh, gate/workflow-pins-test.sh, .github/scripts/app-token.test.sh, runlog, pre-PR review and PR CI.

## Design

The owner uses the existing command. A failed PUT leads to a read of the same PR. A closed, merged record must match its candidate, target and recorded base, with the merge commit on main. An open PR permits up to two more identical PUTs only for an explicit transient server status, with fresh authorization and green checks after each backoff. Each PUT still competes to merge the same open PR once. A fresh read cannot fence an in-flight request. Only a fully read, nonempty bounded response with a single canonical Content-Length and no Transfer-Encoding can authorize another PUT. Transport loss, other or malformed framing, truncated or oversized responses, and malformed success receipts therefore get a readback and no further submission. The final base and hold reads retain their existing race with GitHub.

Superseded: the retry and response-framing rules above (and `fixed_length_body`) were replaced when Land moved to `merge-async`. See `tasks/land-command-workflow.md` and `tasks/970-land-merge-async.md`.

A failure-only step validates the native event and visible owner comment before attempting one same-PR notice. The Actions summary is written first. The run marker and local send-attempt flag cover prior delivery and an uncertain comment POST. Fixed advice and a constructed run URL keep remote text out of the comment. The job already holds issues write.

library: Reuse the existing workflow tree comparator and pinned trusted job. Python uses http.client, json and the existing GitHub read, owner command and branch checks.
