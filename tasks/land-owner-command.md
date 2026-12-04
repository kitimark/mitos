# Land queue from owner commands

goal: Show current native owner commands in visible FIFO order for ordinary, protected and spec PRs. Keep all repository effects read-only.
touches: .claude/README.md, .claude/scripts/land-queue.py, .github/scripts/ci-trust.sh, .github/scripts/ci-trust.test.sh, README.md, docs/process.md, gate/MitosGate/Land/OwnerCommand.lean, gate/MitosGate/Land/VisibleConversation.lean, gate/MitosGate/LandViewCli.lean, gate/MitosGate/ReviewCli.lean, gate/MitosGate/Speech/Stamp.lean, gate/test_land_view.py, ops/runs/2026-12-04/land-owner-command-builder-1.json, tasks/land-open-pr-queue.md, tasks/land-owner-command.md
checks: Run the operator suite, CI trust suite, Lean build, imports, lock, core kernel and comparator, task and run-log checks, and local drift, pin and scope review.

## Design

The owner posts exactly `/land` on a PR to main. The same FIFO covers trusted-path and spec changes. Where the external spec gate requires it, the owner's `spec-approved` label accepts the spec change, and the separate owner comment requests a queue place. This increment only displays the result. The owner continues to perform the merge manually.

modules: The collector owns GETs, pagination and repeat reads. The native owner-command reader checks raw issue comments, current source activity and lifecycle and label events. LandViewCli joins the resulting command to the existing immutable path reader and observed CI. The CI trust script exposes its existing spec-path matcher to the collector so the view also sees toolchain and dependency pins and renamed paths.
reuse: The existing FIFO selects and sorts eligible comment IDs before the display limit is applied. Shared path, CI, provenance and publication readers retain their independent consumers. The private review-conditioned conversation reader is replaced.
library: Land.Fifo already proves that its front has the earliest qualifying comment ID, using Init.Data.List.MinMax and Init.Data.List.Sort.Lemmas. The preview uses that order. No additional dependency is necessary.
fixtures: A valid ordinary request with no reviews, an owner-kept non-spec change, and an approved spec request compete in one queue. An earlier native request wins even if listed later. Exercise pagination, display limits, holds and fresh re-entry, forks/stacks, closure, stale or ambiguous authority, pending and failed checks, and data changes during the scan. External effects are checked through the operator's shell entry with a GET-only GitHub fake.

## Fresh requests and current heads

Only commands created strictly after 2026-12-04 14:00:00 UTC belong to this preview. The boundary is fixed in the implementation and is independent of the time the operator runs the command. It was chosen after the owner settled the protected/spec contract. Earlier comments and equal-second boundary commands never enter its FIFO. The offline cutover fixture includes [the actual command on #804](https://github.com/kitimark/mitos/pull/804#issuecomment-7411792440) from 12:41:34 UTC. An otherwise eligible ordinary companion prevents a missing cutoff from being masked by a spec control.

The preview treats a visible later source-branch update as a new head, even for a clean rebase. A new command must postdate that update and any later retarget, close/reopen or draft-state transition. A required spec label must have been applied by the owner after the same boundary. The live label and its event must agree. An owner can place the command and label in either order on the same head. A plain comment has no creation-time head field. Native GitHub creation and edit times have second resolution, and edits, deletes or a head that moved away and back can be invisible to a snapshot. A readout describes current GitHub evidence and persists no accepted head.

## Boundary for a future worker

The owner authorizes eventual automated landing of protected and spec PRs on the same terms. A future worker needs a separate activation instant and an initially empty admission store. It must bind each original command and applicable spec acceptance to an actual head, record its own replay before a leased update, and invalidate authority on a foreign change. A previously displayed preview row cannot seed that store.

Before any production writer, demonstrate the effective strict up-to-date and no-bypass controls for its actual credential, including the external spec gate. Verify the exact candidate checkout on which required CI ran. A PR workflow can test a synthetic merge commit, and GitHub rebase merges produce new commit IDs. The merge API compares the PR head SHA and has no expected base branch or base SHA argument. A same-head retarget can race the last read. A writer needs server-enforced target confinement or a new owner decision on that race. See the [merge API](https://docs.github.com/en/rest/pulls/pulls#merge-a-pull-request) and [GitHub rebase semantics](https://docs.github.com/en/pull-requests/reference/pull-request-merges#rebase-and-merge-your-commits).
