# Show visible Land requests for manual owner merges

This task describes the review-based projection delivered in #872. The [owner-command projection](land-owner-command.md) replaces its admission rules and operator output.

goal: From a trusted checkout the owner can inspect open PRs, find their visible requests in order and inspect waits and manual cases.
touches: README.md, docs/process.md, .claude/README.md, .claude/scripts/land.sh, .claude/scripts/land-queue.py, gate/Main.lean, gate/MitosGate/ReviewCli.lean, gate/MitosGate/Land/VisibleConversation.lean, gate/MitosGate/LandViewCli.lean, gate/land-view-test.sh, gate/test_land_view.py, tasks/land-open-pr-queue.md, ops/runs/2026-12-04/land-open-pr-queue-builder-1.json, ops/runs/2026-12-04/land-open-pr-queue-builder-2.json
checks: lake build mitos-gate, imports, lock, core checks and comparator, gate/land-view-test.sh, runlog, shellcheck and pre-pr-check.

## Design

Usage is `.claude/scripts/land.sh queue` or `.claude/scripts/land.sh queue --limit 5`. GitHub's open PRs supply the inventory. Repeated reads cost API calls and leave the PR data on GitHub. The owner makes the merge decision.

modules: The collector owns GETs, pagination, repeat reads and its temporary directory. VisibleConversation interprets issue comments, submitted reviews, paginated inline comments and existing review-publication text. LandViewCli joins that evidence to the existing route and CI readers and formats the complete selection. The shell accepts the queue form and dispatches to the reader.
reuse: ReviewCli validates publication bytes and timestamps. SnapshotCli binds the changed paths, trusted CI workflow and exact run attempt. Fifo.select orders the observed comment IDs, including a request waiting for CI. The operator suite exercises the existing readers through the command.
library: Lean.Data.Json is already provided by the existing readers. Fifo uses the toolchain's Init.Data.List.MinMax and Init.Data.List.Sort.Lemmas. This change needs no additional lemma, library or pin.
fixtures: Open PRs across pages with a display limit, repeated requests, hold and new request, command before review, exact-head and stale reviews, missing or skipped CI, opaque and protected/spec paths, moved revisions and closed PRs.

Two shapes were considered. Replacing the numeric Land command would also require migrating its action protocol, callers and mutation suite. Adding a read-only command lets the owner use a manual queue today. A native projection of current PRs can reuse the checked FIFO, path and CI rules. A separate interpreted projection would repeat them or make those cases manual.

The FIFO claim starts with the observed qualifying issue-comment IDs. `Visible.mem_placesAfter` characterizes exactly which comment IDs from the current run are strictly later than the observed review. The existing `Fifo.activeLine_fifo` orders all admitted rows and `Fifo.front_is_earliest` characterizes their front. The standing request needs exactly one earlier eligible positive review. A later positive cannot reinterpret an older request, and a new ambiguous request needs manual clarification. Visible adverse evidence still applies. Cross-surface times must put the review before the request. The repository's `Snapshot.spokeInReview` and `Snapshot.submittedPosts` rules count owner speech and the time a drafted inline comment became visible. An owner review summary with unknown edit time needs manual inspection. A confirmed conflict or failure of the verified latest CI run and attempt releases the place. Another account, app, model name or positive review is insufficient to identify the independent reviewer. The owner confirms that person, the requested head and the base actually reviewed. A deleted event, a head that moved away and back, or a change after the last GET can be invisible. There is no decision to write, retry or transfer approval to a different change.

## Existing consumers and retirement boundary

| Component | Current consumer |
|---|---|
| Local Land | `land.sh queue` reads open PRs. The numeric writer, lock/record logic and private snapshot helper were removed in the [writer retirement](land-writer-retirement.md). |
| Hosted Land | The old decide, apply and report workflow and its private scripts were removed. Earlier workflow revisions and existing artifacts remain in GitHub history. |
| Hook and protection | The PR-state hook reports owner review and outstanding checks. The protection workflow still reads branch protection. The standalone snapshot reader consumes its artifacts. |
| Record and evidence | The record workflow, hook and snapshot still use PR-local evidence. The hook and standalone snapshot can read #586 on protected routes. The owner-command preview uses the shared CI reader. The hook and snapshot still need the shared path reader. |
| Updater and history | The separately dispatched updater and its label cleanup retain their existing behavior. The historical shadow tool can inspect saved Land records. |

The historical writer design calls for creation-time evidence, exclusive replay and a decision at the write boundary. The manual view supplies none of those guarantees. Any later automation needs a separate design and verification. [Review and routing](https://github.com/kitimark/mitos/issues/744) · [Existing admission](https://github.com/kitimark/mitos/issues/819) · [Updater](https://github.com/kitimark/mitos/issues/821) · [FIFO](https://github.com/kitimark/mitos/issues/822) · [Identity](https://github.com/kitimark/mitos/issues/836) · [Write boundary](https://github.com/kitimark/mitos/issues/856) · [Artifact scan](https://github.com/kitimark/mitos/issues/867)
