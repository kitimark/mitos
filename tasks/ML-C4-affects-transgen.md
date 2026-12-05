# ML-C4: Transitive impact between repositories

phase: 2, Mathlib adoption ([#595](https://github.com/kitimark/mitos/issues/595), step 4)
goal: Express impact reachability as the transitive closure of a single dependency step.
statement: `Mitos.Step`, `Mitos.Affects`
touches: core/Mitos/Core/Graph.lean, core/Mitos/Core/Spec/Adequacy.lean, core/Mitos/Core/Spec/Chains.lean, core/Mitos/Proofs/Impact.lean, statements.lock, the eight Refute.lean files listed below, tasks/ML-C4-affects-transgen.md, ops/runs/2026-12-05/ML-C4-builder-1.json
must_not_touch: models.lock, gate/, eval/cheats/, core/Challenge/, core/comparator.json, core/Mitos/Impl/, every mutant manifest
checks: root and core builds, core kernel check and paranoid comparator, imports, lock, paranoid ToyRequire acceptance, cheat corpus, mutant preparation and eight named judgments
budget: 3 iterations · 3h wall · 250k tokens
escalation: hint → automation → stronger model → revisit statement

## Design

A single edge takes either its provider or a repository in its `through` list to the requiring repository. `Step.provides` and `Step.through` express those two cases. `Affects` requires a path of at least one step. The worklist proof starts a path with `.single` and extends it with `.tail`. For completeness, a closed output contains the target of each step from the changed repository or from a repository already in the output. Induction lifts that fact to paths.

library: The repository's Lean v4.36.0 defines `Relation.TransGen`, its constructors `single` and `tail`, and its theorem `trans` in `Init/Core.lean`. The domain-specific relation supplies the two kinds of dependency. The definition uses the existing closure directly.

fixtures: Under `eval/mutants/cases/`, the affected refutations are `impact_binding_repo_affected`, `impact_includes_self`, `impact_direct_only`, `impact_reversed`, `impact_skips_first_edge`, `impact_through_head_only`, `impact_through_ignored` and `impact_through_not_transitive`. The temporary `affects_iff_old` theorem in the PR proves both directions against the previous three-constructor inductive.

## Done when

- The kernel checks the temporary equivalence with no axioms and the downstream impact proofs compile.
- Regenerating the lock removes the four old declarations and adds `Step`, its two constructors and the definition of `Affects`, with the digests in [#655](https://github.com/kitimark/mitos/issues/655).
- All 72 mutant cases prepare as specified, and all eight changed refutations kill their named mutant.
- The listed checks pass and the builder attempt is recorded.

owner_decisions: Wasutan reviews and merges this spec PR after spec approval and the additional trust-critical verification.
