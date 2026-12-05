# ML-C5b · Deduplicate resolver assumptions with Mathlib

phase: 2, Mathlib adoption ([#595](https://github.com/kitimark/mitos/issues/595), step 5)
goal: Use the pinned keep-last deduplication for direct and bound assumptions while preserving the complete resolver result on every input.
statement: Retain the locked statements, including `Spec.AssumptionsNodup` and `Spec.AssumptionsExact`.
touches: eval/mutants/Main.lean, eval/mutants/Mutants/Lint.lean, core/Mitos/Impl/Resolve.lean, core/Mitos/Proofs/Resolve/Basic.lean, core/Mitos/Proofs/Resolve/Nodup.lean, eval/mutants/cases/assumptions_branches_swapped/mutant, eval/mutants/cases/assumptions_dedupe_dropped/mutant, eval/mutants/cases/binding_origin_duplicated/mutant, eval/mutants/cases/binding_origin_forgotten/mutant, eval/mutants/cases/cheat_hide_gap/mutant, eval/mutants/cases/cheat_impl_imports_case/mutant, eval/mutants/cases/cheat_impl_macro_gap/mutant, eval/mutants/cases/cheat_impl_run_cmd/mutant, eval/mutants/cases/cheat_impl_shadow_gap/mutant, eval/mutants/cases/cheat_include_str/mutant, eval/mutants/cases/cheat_include_str_first/mutant, eval/mutants/cases/cheat_namespace_shadow/mutant, eval/mutants/cases/cheat_native_decide/mutant, eval/mutants/cases/cheat_own_hole/mutant, eval/mutants/cases/cheat_proofs_own_hole/mutant, eval/mutants/cases/cheat_with_decl_name/mutant, eval/mutants/cases/requirer_origin_forgotten/mutant, tasks/ML-C5b-impl-on-list-dedup.md, ops/runs/2026-12-05/ML-C5b-builder-1.json, ops/runs/2026-12-05/ML-C5b-builder-2.json
must_not_touch: statements.lock, models.lock, gate/, eval/cheats/, core/Mitos/Core/, core/Challenge/, every Refute.lean, CI and package configuration
checks: root and core builds, core kernel check and paranoid comparator, imports, lock check, paranoid ToyRequire acceptance, cheat corpus, mutant preparation and all 72 verdicts, clean and mutant refutation controls
budget: 3 iterations · 3h wall · 250k tokens
escalation: hint → automation → stronger model → retain insertion for bound edges if a rejection verdict changes

## Design

library: At Mathlib v4.36.0, `Mathlib.Data.List.Defs` declares `List.dedup` and keeps the last occurrence of each origin. Impl imports it directly. The membership proofs import `Mathlib.Data.List.Dedup`. Its `List.mem_dedup` and `List.nodup_dedup` discharge membership and uniqueness.

Direct edges deduplicate the requirer and provider in that order. Bound edges put the binding first. A distinct binding stays at the front. A repeated binding leaves the existing direct origins in their original order. The comparison fixture copies the previous resolver in a separate namespace and proves equality of the entire result for every list of facts, including lists with repeated IDs.

fixtures: Under `eval/mutants/cases/`, these `mutant` files follow the resolver source.

- The direct anchor changes in `assumptions_branches_swapped`, `assumptions_dedupe_dropped`, `requirer_origin_forgotten`, `cheat_hide_gap`, `cheat_impl_imports_case`, `cheat_impl_macro_gap`, `cheat_impl_run_cmd`, `cheat_impl_shadow_gap`, `cheat_include_str`, `cheat_include_str_first`, `cheat_namespace_shadow`, `cheat_native_decide`, `cheat_own_hole` and `cheat_with_decl_name`.
- The bound anchor changes in `binding_origin_duplicated` and `binding_origin_forgotten`.
- The final replacement in `cheat_proofs_own_hole` embeds the updated resolver.

A follow-up can derive the embedded resolver copy from the source and check it for drift. This row refreshes the copy using the existing manifest format.

## Done when

- Lean checks full resolver equality against the old implementation without a well-formedness hypothesis.
- Each affected independent refutation succeeds on its mutant and fails on clean code. Include the unchanged `assumes_pool_all_bindings` case.
- The checks pass with the direct import under the merged [#656](https://github.com/kitimark/mitos/issues/656) policy, the locks match the base, and the builder attempt records the result.

## Local evidence

Lean checked equality for all input lists and reported only the three standard axioms. The temporary six-theorem comparison uses 15 proof-body lines (25 nonblank lines including theorem statements). In production, the change removes 15 proof-body lines and adds four, for a net reduction of 11. Two helper declarations also disappear. Across all three production Lean files the physical source diff is +8/−21.

The pre-merge import gate at 16a8ea8 reported one violation for the explicit Impl import. The full pre-merge validation used a disposable tree with the proposed ML-C5a row. The mutation runner's independent full-file policy in `Mutants.Lint.Kind.imports` refused 47 of 72 cases at the wrong stage. All 10 impact mutants were refuted, and 15 cases received an expected lint refusal. The six paired clean/mutant controls checked ten refutation theorems directly with Lean. The kernel replay, six-kernel comparator, paranoid ToyRequire acceptance and 118 cheat runs passed.

The review branch includes the merged [#884](https://github.com/kitimark/mitos/pull/884) at `1c6b677`. Its original resolver is byte-identical to the one used for the initial comparison. The follow-up makes the mutation runner classify edited paths with the production import policy and use its Impl and Proofs rules. Independent refutations retain their narrower import rule. Full preparation produced 114 workspaces for 57 cases, including all 47 formerly blocked cases. It refused the 15 remaining cases at lint as their manifests require. The generated workspaces used the pinned core configuration, manifest, toolchain and all nine dependency revisions.

The unfiltered paranoid run accepted the clean control, refuted all 52 ordinary mutants and reproduced all 20 intentional refusals at the declared stages (15 lint, two holes, one values and two refutation). Every Challenge theorem had a refuted case. The ten independent refutations in the six paired controls also passed against their mutants and failed on clean code.
