# ML-C5a: Direct library imports in Impl

phase: 2
goal: Let Impl declare its direct dependency on the pinned libraries.
statement: none (import policy)
touches: `gate/MitosGate/Imports.lean`, `gate/imports-test.sh`, `tasks/ML-C5a-impl-row-takes-libraries.md`, `ops/runs/2026-12-05/ML-C5a-builder-1.json`
must_not_touch: other policy rows and gate files, `core/`, `eval/cheats/`, `.github/`, package and toolchain pins, statement and model locks
checks: build, core check and paranoid comparator, imports, printed policy, imports-test, mitos-lint-test, lock check, plugin acceptance, cheats, runlog
budget: 1 iteration · 1h wall · 80k tokens
escalation: hint → stronger model

## Design

[Issue #656](https://github.com/kitimark/mitos/issues/656) applies the shared package roots to the existing Impl paths. ML-C0b established `Batteries` beside `Mathlib` for the resolver spec and Proofs. The Impl row uses the same `libraryRoots` and retains `Mitos.Core` and `Mitos.Impl`. The exact list is pinned at the path of the production resolver.

library: Reuse `MitosGate.Imports.libraryRoots`. This row adds no Lean definition, theorem or package dependency. In Mathlib v4.36.0, `Mathlib.Data.List.Defs` declares `List.dedup`. The direct import for the [resolver pilot](https://github.com/kitimark/mitos/issues/657) is exercised in an isolated Impl fixture.

fixtures: The direct Mathlib import changes from reject to accept in `core/Mitos/Impl`, `core/Mitos` and `core/Mitos/ProofsX`. At `core/Mitos/Impl/Resolve.lean` exercise the pilot's module and a Batteries module separately, and reject package-name lookalikes. The twelve-line policy fixture pins the exact row delta.

## Done when

- The import CLI accepts the three Impl paths and reports zero violations on the repository.
- The printed policy gains only Batteries and Mathlib in Impl. Surface and Challenge still reject both packages.
- The PR records the checks and their results, and includes the builder run record. The owner merges after trust-critical review.
