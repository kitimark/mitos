# ML-C2: Injectivity of derivation keys

phase: 2
goal: State that a chain in `derivations fs` is uniquely determined by its key when `fs` is well formed.
statement: `Mitos.derivations_key_inj`
touches: core/Mitos/Core/Spec/Derivations.lean, statements.lock, tasks/ML-C2-key-inj-on-set-injon.md, ops/runs/
must_not_touch: models.lock, gate/, eval/cheats/, core/Challenge/, core/comparator.json, all other core source files
checks: core build, lake check, lake comparator --paranoid, imports, lock --check, gate/lock-meaning-test.sh, accept-toy, cheats
budget: 2 iterations · 2h wall · 150k tokens
escalation: hint → automation → stronger model → revisit statement

## Context

[#653](https://github.com/kitimark/mitos/issues/653) is step 2 of [#595](https://github.com/kitimark/mitos/issues/595). ML-B6 established the set-based form for `WellFormed.injOn`, and ML-C1 merged in [#770](https://github.com/kitimark/mitos/pull/770).

## Design

depth: build
revisit_when: none
modules: `Mitos.Core.Spec.Derivations` defines the chains of a fact list and proves that their keys distinguish them.
types: none added
statements: `theorem derivations_key_inj {fs : List Located} (wf : WellFormed fs) : Set.InjOn Chain.key {c | c ∈ derivations fs}`
reuse: Introduce the two chains, their membership proofs and the key equality, then use the existing direct and bound cases.
library: `Mathlib.Data.Set.Operations` supplies `Set.InjOn` through `Mitos.Core.Graph`. Set-builder notation uses `Set.ofPred`. Membership reduces to list membership, so callers can pass their existing proofs. The case analysis uses the constructors of Mitos derivations and the well-formedness of this fact list.
fixtures: Four calls in the core spec and two in the resolver proofs exercise the statement. The lock-meaning test also counts seven uses of `wf.injOn` in this module.
threat_model: none (the change restates a proved proposition and adds no executable check)
cut_line: the key injectivity statement, its proof introduction and its generated lock entry
deferrals: [ML-C3](https://github.com/kitimark/mitos/issues/654) owns `derivations_single_provider`.
owner_decisions: The owner supplies spec approval and arranges independent review at the PR head.

## Done when

- [x] The core and all callers compile on Lean 4.36.0.
- [x] Only the lock entry for `Mitos.derivations_key_inj` changes. Its generated digest is `fe4781947eeaf1fdd1638a97bcaab3a0`.
- [ ] External kernel checks and acceptance pass. Local Bubblewrap setup stopped the kernel check, paranoid comparator and ToyRequire judgment. The existing type-error fixture also returned no verdict.
- [x] The imports, lock and lock-meaning checks pass.
- [x] The change introduces no `sorry` or axiom, and the builder run is recorded.
