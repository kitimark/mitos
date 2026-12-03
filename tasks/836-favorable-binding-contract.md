# Prove which prior PASS a bare owner command freezes

goal: Give consumers a public Lean characterization of the existing #836 selection and reviewer checks.
statement: `OwnerReview.bind_bare_iff`, `OwnerReview.Review.eligible_iff`, `ReviewAdmission.passEvidence_eligible_iff`
touches: gate/MitosGate/OwnerReview.lean, gate/MitosGate/ReviewAdmission.lean, tasks/836-favorable-binding-contract.md, ops/runs/2026-12-03/836-favorable-binding-contract-builder-1.json
checks: `gate/review-evidence-test.sh`

## Design

library: Use `OwnerReview.bind_names_prior`, the existing selection proof and standard `List`
filter membership. `ReviewAdmission` already compares a folded publication to the diff's
attestations. The theorems characterize those same executable definitions. [Binding review findings](https://github.com/kitimark/mitos/issues/836#issuecomment-7325920231)

Given an authenticated original bare owner command, `bind_bare_iff` characterizes success
for a particular binding. The command and creation record must agree. The recorded policy
must allow bare approval. Among rows with IDs below the owner comment ID, IDs strictly
increase and timestamps never decrease or exceed the command time. On the recorded
creation head the eligible prior rows must consist of exactly the selected review,
with its frozen evidence, and every potentially eligible PASS must be resolved.

`Review.eligible_iff` requires a PASS, a present publication and eligible review evidence.
`passEvidence_eligible_iff` identifies the exact supplied participant record that can support
that evidence. Exactly one attestation must carry the review ID. That attestation must
match the reviewed head, base and body digest. Its reviewer must be outside the nonempty
contributor list. The classifier has no model or tool input. A caller supplying the participants
must authenticate the actual reviewer and every author or fixer of that diff in one identity
namespace. The prefix source must also establish completeness and publication state at the
instant of the owner command.

The ordinary snapshot uses the existing `bindOriginals` and `recheck` before constructing
its pin. #856 can use these selection facts when consuming an independently verified pin.
It must establish that the pin, queue front, head, base, adverse standing, protections and
required CI still apply at the write. #836 continues to track original evidence sources,
and #819 owns activation.
