# ML-C3: Exactly one provider

phase: 2, Mathlib adoption
goal: Express the single provider of a direct derivation as a unique matching fact.
statement: `Mitos.derivations_single_provider`
touches: core/Mitos/Core/Spec/Derivations.lean, statements.lock, tasks/ML-C3-single-provider-exists-unique.md, ops/runs/2026-12-05/ML-C3-builder-1.json
checks: root and core builds, core kernel check and paranoid comparator, imports, lock and lock-meaning test, paranoid ToyRequire acceptance, cheat corpus
budget: 2 iterations · 2h wall · 150k tokens

## Design

The hypotheses and left side of the equivalence are unchanged. The right side is `∃! p, p ∈ fs ∧ matchesB c.requirement p = true`. With no binds, `mem_derivations_of_noBinds` supplies the direct chain and its matching provider. Well-formedness turns equal fact IDs into equal facts. In the reverse direction, uniqueness identifies the two providers, and `congrArg Located.id` gives the required ID equality.

library: On Mathlib v4.36.0, `Mathlib.Basic.ExistsUnique` declares `ExistsUnique`, its notation and `ExistsUnique.unique`. The proof uses the library eliminator directly. The Mitos-specific steps connect membership in a derivation to a matching fact and use `WellFormed.injOn` for ID injectivity.

fixtures: The existing lock-meaning test checks all seven `wf.injOn` calls in the module.
threat_model: This row restates a proved proposition and adds no executable check.
owner_decisions: The owner applies spec approval and merges after independent review.
