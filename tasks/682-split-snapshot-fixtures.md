# 682: split Snapshot fixtures into topic modules

phase: n/a (CI and toolchain milestone, issue #682)
goal: `gate/MitosGate/Snapshot/Fixtures.lean` is gone, and the same theorems live in six topic modules that Lake can compile in parallel
statement: none (tooling task). Every theorem statement is unchanged.
touches: gate/MitosGate/Snapshot/Fixture/World.lean, gate/MitosGate/Snapshot/Fixture/Hold.lean, gate/MitosGate/Snapshot/Fixture/Step.lean, gate/MitosGate/Snapshot/Fixture/Merge.lean, gate/MitosGate/Snapshot/Fixture/Retire.lean, gate/MitosGate/Snapshot/Fixture/Bare.lean, gate/MitosGate/Snapshot.lean (imports only), gate/MitosGate/Snapshot/NoteFixtures.lean (one import), tasks/682-split-snapshot-fixtures.md, ops/runs/
must_not_touch: statements.lock, models.lock, core/, eval/, .github/, plan/, gate/snapshot-test.sh, and every gate Lean file other than the ones in `touches`
checks: `lake build MitosGate.Snapshot`, `lake exe mitos-gate imports`, `lake exe mitos-gate lock --check`, `bash gate/snapshot-test.sh`, `bash .claude/scripts/plan-tasks.test.sh`
budget: 4 iterations · 3h wall · 200k tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

[#682](https://github.com/kitimark/mitos/issues/682). The old module was one compile unit, so a
change under it rebuilt every `decide +kernel` fixture in each CI job. #630 has merged, so the
file is free. #510 rebases onto this split, and #693 is editing the snapshot at the same time, so
this change is a move: same declarations, same namespace, no new behavior.

## Design

depth: build. The modules are the old file cut on topic boundaries. Each declaration's text is
the text it had in `Snapshot/Fixtures.lean`.
revisit_when: none

modules:

| File | Topic | Lines | Layout it copies |
| --- | --- | --- | --- |
| `gate/MitosGate/Snapshot/Fixture/World.lean` | the fixture world | ~64 | the old file's header and its shared `def`s |
| `gate/MitosGate/Snapshot/Fixture/Hold.lean` | a failed read | ~52 | the old file's `decide +kernel` theorems |
| `gate/MitosGate/Snapshot/Fixture/Step.lean` | the land step | ~100 | the old file's `decide +kernel` theorems |
| `gate/MitosGate/Snapshot/Fixture/Merge.lean` | the merge plan | ~69 | the old file's `decide +kernel` theorems |
| `gate/MitosGate/Snapshot/Fixture/Retire.lean` | a review retires the approval | ~85 | the old file's `decide +kernel` theorems |
| `gate/MitosGate/Snapshot/Fixture/Bare.lean` | a bare land | ~73 | the old file's `decide +kernel` theorems |

types: none added. `Fixture.g`, `Fixture.pull`, `Fixture.reads`, `Fixture.hA`, `Fixture.planOf`
and `Fixture.stepOf` stay in namespace `MitosGate.Snapshot.Fixture`.
statements: the 96 theorems keep their names and their statements. `MitosGate.Snapshot`'s axiom
check still folds every theorem whose name starts with `MitosGate.Snapshot.Fixture`.
reuse: `MitosGate.Snapshot.Obs`. The five theorem modules import `World` and nothing else of the
split, so they do not wait on each other's proofs.
library: none. The split moves the existing fixture declarations and adds no definition or lemma.
None of them is a Mathlib or Batteries name, and `gate/MitosGate/Imports.lean` still closes this
layer to Init, Std, Lean and MitosGate.
fixtures: the same fixtures, moved. `NoteFixtures` imports `World` only.
cut_line: ships the six modules and the two import updates. It does not change a statement, a
proof term, `snapshot-test.sh`, or the axiom check's named list.
deferrals: none
owner_decisions: none. The owner merges because the PR touches `gate/`.

Choices and reasons:

- Six modules, not a barrel. A `Fixtures.lean` that only imports the six would keep the old
  import path, and `NoteFixtures` would rebuild when any theorem module changed. Callers import
  the module that owns the names they use. `World` is definitions only, so it elaborates quickly
  and the theorem modules then compile together.
- The namespace stays `MitosGate.Snapshot.Fixture`. A sub-namespace per topic would rename every
  theorem. `Snapshot.Fixture.g` and the axiom-check prefix stay valid.
- Shared definitions that two topics use (`planOf`, `unreviewed`, `skippedRabbit`) live in
  `World`. A theorem module that imported another theorem module would wait for that module's
  proofs. Helpers one topic uses stay beside that topic's theorems (`rename` in `Retire`,
  `bareAt` in `Bare`, `unreviewedPlan` in `Merge`).
- `aCommentOfAnUnlistedReviewIsAFailedRead` stays in `Retire`, beside `rename`, which is the
  value it is about. `eachFailedReadIsIncomplete` stays in `Hold`.

## Done when

- [ ] all `checks` pass locally
- [ ] no `sorry`, no new axioms
- [ ] run-log record written (ops/runs/)
