# Independent verdicts on a Claude or GPT author's work

goal: Admit a reported GPT PASS for a reported Claude author and require one independent top-tier PASS on critical work.
statement: Land.criticalCoverIsAnIndependentTopTierPassOrWordingOnly, Provenance.admittedRequiredHasEffort
touches: gate/MitosGate/{ModelIdentity,Land,Provenance,Snapshot}.lean, gate/MitosGate/Provenance/{Fixtures,OutsideFixtures}.lean, gate/MitosGate/Shadow/Reading.lean, gate/MitosGate/Snapshot/{Fixture,NoteFixtures.lean}, gate/{land-test.sh,snapshot-test.sh,provenance-provider-mutants.py}, AGENTS.md, docs/process.md, .{agents,claude}/skills/kitimark-mode/, .{agents,claude}/skills/poteto-mode/playbooks/, .agents/scripts/agents-roster.tsv
checks: root build and axiom audits, Land and provenance entry points, imports, lock, runlog, roster and local pre-PR review

## Design

Use the existing author resolution and standing events. For a reported author, a passing verifier must have a different provider and family. The canonical model-less outside-author exception still requires an independent Claude PASS. Evaluate actual effort on the source event before projecting eligibility into the snapshot. A critical path, unread paths or the spec-approved label require a qualifying top-tier PASS. Both witness requirements apply to that same event.

library: ModelIdentity uses Lean's List.all_eq_true and List.contains with the existing key and family lemmas. Land uses the existing carry and standing relations. Provenance extracts standing witnesses with List.any_eq_true, Option.any_eq_true and the Bool equivalences in Init. Shadow reuses Land.coverIsAnotherJudgesWord to obtain a standing event. Kernel decision proofs cover the finite cases in the provenance and snapshot fixtures. No new imports are needed.

threat_model: Admission consumes the existing trusted root attribution of a review to its actual giver. The model and effort are reported by that giver. Neither the record nor a witness of its poster attests the runtime configuration. Standing adverse events, author resolution, carry, owner approval and ownership remain separate prerequisites. Publication belongs to #817.

## Done when

The shared source decision accepts one qualifying independent verdict in each direction, holds on missing favorable evidence and preserves standing adverse results. The owner reviews the initial GPT top-tier entry and lands the gate change. [Owner decision](https://github.com/kitimark/mitos/issues/824#issuecomment-7305638389)
