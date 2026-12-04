# Show visible Land requests for manual owner merges

goal: From a trusted checkout the owner can inspect open PRs, find their visible requests in order and inspect waits and manual cases.
touches: README.md, docs/process.md, .claude/README.md, .claude/scripts/land.sh, .claude/scripts/land-queue.py, gate/Main.lean, gate/MitosGate/ReviewCli.lean, gate/MitosGate/Land/VisibleConversation.lean, gate/MitosGate/LandViewCli.lean, gate/land-view-test.sh, gate/test_land_view.py, tasks/land-open-pr-queue.md, ops/runs/2026-12-04/land-open-pr-queue-builder-1.json
checks: lake build mitos-gate, imports, lock, core checks and comparator, gate/land-view-test.sh, runlog, shellcheck and pre-pr-check.

## Design

Usage is `.claude/scripts/land.sh queue` or `.claude/scripts/land.sh queue --limit 5`. GitHub's open PRs supply the inventory. Repeated reads cost API calls and leave the PR data on GitHub. The owner makes the merge decision.

modules: The collector owns GETs, pagination, repeat reads and its temporary directory. VisibleConversation interprets native issue comments, submitted reviews and existing review-publication text. LandViewCli joins that evidence to the existing route and CI readers and formats the complete selection. The shell dispatches to the reader before entering the numeric writer.
reuse: ReviewCli validates publication bytes and timestamps. SnapshotCli binds the changed paths, trusted CI workflow and exact run attempt. Fifo.select orders the observed comment IDs, including a request waiting for CI. The operator suite exercises the existing readers through the command.
library: Lean.Data.Json is already provided by the existing readers. Fifo uses the toolchain's Init.Data.List.MinMax and Init.Data.List.Sort.Lemmas. This change needs no additional lemma, library or pin.
fixtures: Open PRs across pages with a display limit, repeated requests, hold and new request, command before review, exact-head and stale reviews, missing or skipped CI, opaque and protected/spec paths, moved revisions and closed PRs.

Two shapes were considered. Replacing the numeric Land command would also require migrating its action protocol, callers and mutation suite. Adding a read-only command lets the owner use a manual queue today. A native projection of current PRs can reuse the checked FIFO, path and CI rules. A separate interpreted projection would repeat them or make those cases manual.

The FIFO claim starts with the observed qualifying issue-comment IDs. `Visible.mem_placesAfter` characterizes exactly which comment IDs from the current run are strictly later than the observed review. The existing `Fifo.activeLine_fifo` orders all admitted rows and `Fifo.front_is_earliest` characterizes their front. Cross-surface submission times must put the review before the request. Another account, app, model name or positive review is insufficient to identify the independent reviewer. The owner confirms that person, the requested head and the base actually reviewed. A deleted event, a head that moved away and back, or a change after the last GET can be invisible. There is no decision to write, retry or transfer approval to a different change.

## Existing consumers and retirement boundary

| Component | Current consumer and retirement condition |
|---|---|
| Numeric `land.sh <pr>`, its lock, remembered comment ID and private `lib/land-snapshot.sh` | The documented local action command and its mutation suite still use these. A separate change can replace the numeric contract with a read-only lookup, then remove its private code and write-specific tests together. |
| `land.yml`, decide/apply/report, protection and updater workflows | The deployed workflow declares `LAND_MERGE: 'on'`. The decide job builds the full Land snapshot. The PR-state hook reads its own limited list and shares the route, CI and evidence readers. Both still use existing protected provenance and ordinary admission. CI calls the protection, decide, apply and report suites directly. `cache-key.test.sh` and `Workflow.AppTokenPins` check the workflows. Retirement requires migrating those callers and pins while retaining the owner's controls. |
| Record/capture, receipt histories and the shared route/CI readers | The record workflow, existing hook and snapshot still consume these. The new view reuses the path and CI readers. Retiring the old capture machinery requires accounting for its non-queue consumers and testing the protected path separately. |

The historical writer design calls for creation-time evidence, exclusive replay and a decision at the write boundary. The manual view supplies none of those guarantees. Any later automation needs a separate design and verification. [Review and routing](https://github.com/kitimark/mitos/issues/744) · [Existing admission](https://github.com/kitimark/mitos/issues/819) · [Updater](https://github.com/kitimark/mitos/issues/821) · [FIFO](https://github.com/kitimark/mitos/issues/822) · [Identity](https://github.com/kitimark/mitos/issues/836) · [Write boundary](https://github.com/kitimark/mitos/issues/856) · [Artifact scan](https://github.com/kitimark/mitos/issues/867)
