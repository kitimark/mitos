# Shared receipt and owner-binding decision (#819)

goal: Connect the typed receipt fold to the existing immutable owner binding and current admission check.
statement: Reuse the owner-binding and exact-head recheck in `MitosGate.OwnerReview`, including `check_ok_iff`.
touches: gate/MitosGate/ReviewCli.lean, gate/MitosGate/ReviewAdmission.lean, gate/MitosGate/ReviewAdmission/Fixtures.lean, gate/review-admission.test.py, tasks/819-cutover-admission.md, ops/runs/2026-12-01/819-cutover-admission-builder-1.json
must_not_touch: live policy, workflow and hook entry points, updater, FIFO, #586, dependency pins
checks: `lake build mitos-gate`, `lake build +MitosGate.ReviewAdmission.Fixtures`, `python3 -I gate/review-admission.test.py -v`, offline review fold checks

## Design

library: Reuse the existing receipt fold's Std.Data.TreeMap and Lean JSON, Speech.isSha, and OwnerReview's bind, check, and checked head and comment ID subtypes. Use List.mapM and List.find? to reuse the validated receipt order and frozen review ID. No new dependency.

`ReviewCli.fold` produces a checked typed value internally while the v1 command keeps its
existing JSON shape. The check validates captured evidence as supplied. It cannot establish
completeness or event authenticity from receipt JSON alone.

`ReviewAdmission.bind` consumes the immutable creation observation for one authenticated owner
command. Its checked fold must be for that PR and cover the named head. A visible unreceipted
publication makes the history incomplete. The original owner-event prefix must match the
ordered receipt facts and publication presence. For an eligible review, an attestation names the
publication ID, digest, base, head and reviewer principal. The reviewer must be absent from the
authenticated contributor set for that diff. The binding freezes this evidence. On readback
`ReviewAdmission.check` requires the same active owner action, reviewer, publication digest and
base, as well as current protections and exact-head CI. Retained adverse witnesses can reject
admission even if a caller reports clear standing. Missing or unreconciled migration coverage
holds. The live collector must pin its
fresh ref tip to the PR head being admitted. The v1 generic fold checks the supplied buckets and
does not attest current tip or bucket order.

The offline integration test goes from synthetic status and comment lists through the actual
receipt fold, binding and recheck, and compares the resulting decisions to the existing 12
expectations. It exercises one decision projection. See [the ordinary cutover](819-ordinary-cutover.md)
for the workflow and hook integration and outstanding production evidence.

## Conditions identified at the admission preparation stage

1. **Verify the producer and capture.** The merged receipt transport has injected callbacks and
   requires original authenticated opening and publication deliveries. The legacy `record`
   workflow at this stage had no opening or receipt capture. Verify the coordinated workflow's
   trusted event source and original owner-action capture, persist the frozen binding, and verify
   the configured app's authentic receipt write and exact readback using owner-authorized evidence.
   Resolve completeness, late and missing deliveries, and independent reviewer attestation.
2. **Establish standing.** Refresh the open-PR inventory immediately before the switch. Transfer or
   hold every standing FAIL and HOLD with genuine source, giver, reviewed head and order. Resolve
   supersession with authenticated evidence from the same actual giver and preserve adverse
   receipts after edits and deletions. Start with an empty queue. Every pre-cutover owner approval expires, including an explicit approval. Only a trustworthy new ordinary opening can enroll.
3. **Wire the consumers together.** Route from complete changed-path evidence, including renames.
   Use existing protected-path and spec rules on their bounded legacy path. Use the shared decision
   in snapshot admission and hook output for the ordinary path. Keep actual replay eligibility
   distinct from exact-head merge readiness. Verify any identical-content carry using existing
   updater-only proofs while retaining the frozen reviewed head, and require green CI on the actual
   merge head. Revalidate receipt standing at apply. The existing conversation digest covers
   comments and reviews, and receipt statuses can change independently.
4. **Verify the real cutover.** Demonstrate the same decision at the actual workflow and hook entry
   points and zero #586 reads on the ordinary path, including failures and retries. Protected and
   other remaining consumers govern #586 retirement. This bounds the earlier #843 checklist's
   zero-read condition to the ordinary path. Activate all affected consumers together under the
   owner's control.
