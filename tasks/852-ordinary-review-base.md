# Read ordinary reviews after main advances

goal: Read ordinary review evidence when the PR detail still names a historical main commit.
statement: none (REST observation and native readers)
touches: gate/land_current_review.py, gate/review_receipts.py, gate/MitosGate/SnapshotCli.lean, gate/MitosGate/ProvenanceCli.lean, gate/test_land_current_review.py, gate/test_land_review_routes.py, tasks/819-ordinary-cutover.md, tasks/852-ordinary-review-base.md, ops/runs/2026-12-03/852-ordinary-review-base-builder-1.json
checks: native build, offline review evidence, workflow snapshot and PR-state hook, imports, statement lock and append-only run log
budget: The issue gives no time, iteration or token limit. Local Lean builds run one at a time with a 15-minute timeout.

## Design

library: Reuse the validated reported SHA from `SnapshotCli.routePin`, the existing REST comparison and local Git fallback, and `ordinaryAdmission` in both consumers. The receipt reader uses `SHA`, `Pull.read`, and the existing authenticated GET. The change needs no theorem or dependency.

The observer keeps the PR base ref and reported SHA stable while it reads receipts. After reading the PR again it confirms the tip of main at the branch endpoint. The observed main tip and PR head identify the reviewed diff. The native consumers match the reported SHA to the one they observed while routing. The FIFO fixture checks that an ordinary neighbor with stable historical PR base metadata retains its existing terminal CI result.

The offline workflow and hook exercise both the immutable comparison and the local Git path when the comparison is missing. Inconsistent PR reads, a change to main, a contradictory comparison, or missing corroboration hold the PR. Existing adverse evidence remains observable. Production activation and the remaining release evidence belong to [#819](https://github.com/kitimark/mitos/issues/819). The policy decision and other follow-ups remain in [#852](https://github.com/kitimark/mitos/issues/852).
