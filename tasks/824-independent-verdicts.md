# Additional GPT verdicts on Claude-authored work

goal: Preserve every previous admission and allow a known GPT verifier to review a reported Claude author.
statement: Provenance.mainAdmissionPreserved, Provenance.openAiOtherFamily_iff, Provenance.admittedRequiredHasEffort, ModelIdentity.openAiTopTier_iff
touches: gate/MitosGate/{ModelIdentity,Land,Provenance,Snapshot}.lean, gate/MitosGate/Provenance/{Compatibility,Fixtures,OutsideFixtures}.lean, gate/MitosGate/Shadow/Reading.lean, gate/MitosGate/Snapshot/{Fixture,NoteFixtures.lean}, gate/{land-test.sh,shadow-test.sh,snapshot-test.sh,provenance-provider-mutants.py}, AGENTS.md, docs/process.md, .claude/README.md, .{agents,claude}/skills/swarm/SKILL.md, .{agents,claude}/skills/kitimark-mode/, .{agents,claude}/skills/poteto-mode/playbooks/, .agents/scripts/agents-roster.tsv
checks: root build and axiom audits, native Land, snapshot, shadow, hook and provenance entry points, imports, lock, runlog, roster and local pre-PR review

## Design

The owner's [scope correction](https://github.com/kitimark/mitos/issues/824#issuecomment-7307308951) applies to the [blocking review of the first head](https://github.com/kitimark/mitos/pull/827#issuecomment-7307322354). The baseline is main at `fc9750a5e214c0d241548e5af3b81a2069de5d83`.

| Requirement | Existing admission on main | Addition for an author reporting a recognized Claude model |
| --- | --- | --- |
| Other-family PASS | A recognized Claude verifier from another family, including Sonnet on an Opus author's work. This test does not consult effort. | A named, known OpenAI GPT verifier with reported effort. |
| Top-tier PASS on a critical path, unread paths or the spec-approved label | Claude Opus at actual effort xhigh or max. Another giver may supply this even for an Opus author. | The exact OpenAI model `gpt-6.2-astra` at actual effort xhigh or max. |

Each PASS must stand on the reviewed content and come from someone other than the author. The two requirements can use separate events. A qualifying Astra PASS on Claude work or an Opus PASS on GPT work can satisfy both. A GPT verifier contributes neither witness on GPT/Codex or other outside authors' work. A permitted model-less outside author still needs an independent Claude PASS. The trusted Claude root's wording-only classification for a known author retains its existing rules. Standing FAIL and HOLD still block every favorable path.

library: The compatibility theorem quantifies over observations, source facts and labels. Its premise freezes the former Land cover and source guard, including actual Opus effort. The proof carries their witnesses into the production admission. The source and projection continue to use the existing author resolution, standing and carry predicates. The kernel checks finite model membership and fixture outcomes. Snapshot audits the compatibility theorem's axioms with the policy lemmas.

threat_model: The existing trusted source attributes the review to its giver. The giver reports the model and effort. A posting identity cannot attest the runtime model. An unknown value supplies no required fact. The ordinary Claude route and the trusted-root wording classification keep their prior effort-independent meanings. Author attribution, ownership and publication remain under their existing controls. The status writer belongs to #817 and verifier self-posting belongs to #818.

## Historical names

`CriticalCoverIsAnOpusPassOrWordingOnly` now admits either qualifying top-tier model under `CriticalCoverIsATopTierPassOrWordingOnly`. `requiresOpus` and `opusPass` described the old source rule. `requiresTopTier` and `topTierPass` implement the extended rule. Sonnet alone still falls short on a trust path or critical label, as the earlier `trustPathWithoutAnOpusPassMergesNothing` and `labelAloneRequiresQualifyingOpus` fixtures required.

## Done when

Kernel-checked compatibility, the original Claude fixtures and the additional GPT cases pass. The earlier PR description and first run record describe the superseded head. Independent review of the corrected commit and landing remain with the owner.

## Local review of the correction

The builder ran the repository's drift, pin, scope and no-comments reviews on `6623082` against main and the first PR head. The reviewers used the Codex host's inherited settings. Their exact runtime models and efforts were unavailable.

- Drift restored the advisory-review rule in both swarm skills and the requirement to qualify for the root wording exception in both merge checklists.
- Scope restored this task's Design heading so the plan checker reads its library declaration. The first PR description remains a record of the superseded head.
- Pin passed four isolated baseline checks. Nine restrictive edits each caused a failure. Four removed legacy admissions: ordinary Claude with no effort, trusted-root wording with no effort, Claude on another Claude family, and the separate Opus witness for an Opus author. The other five removed critical Astra, ordinary Terra, low ordinary GPT effort, critical xhigh or critical max.
- No-comments found zero added or deleted code comments or suppressions against either base.

The root `lake build` completed all 1,416 jobs, including the Snapshot axiom audit. The positive subset of the snapshot and Shadow suites passed 21 assertions through the native CLI, including the historical #257 replay. The queue and answer entry points selected #153, the archived Shadow window matched its golden report, and the archived #488 record rendered, decoded and admitted its independent Opus at xhigh. Imports, the statement lock, run-log validation, all 87 roster checks and all 51 task checks passed. Local `lake check` and `lake comparator --paranoid` stopped at bubblewrap's read-only UID map before kernel replay.
