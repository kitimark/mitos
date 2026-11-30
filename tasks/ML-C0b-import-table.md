# ML-C0b: Typed import policy

phase: 2
goal: One typed table supplies the direct import policy and the `mitos-gate imports --policy` report.
statement: none (tooling task)
touches: `gate/MitosGate/Imports.lean`, `gate/MitosGate/ImportsCli.lean`, `gate/MitosGate/Surface.lean`, `gate/MitosGate/Accept.lean`, `gate/Main.lean`, `gate/LintTest.lean`, `gate/imports-test.sh`, `docs/process.md` (one sentence), `plan/phase-3.md` and `tasks/P3-002-model-corpora.md` (import policy references only), `tasks/ML-C0b-import-table.md`, `ops/runs/`
must_not_touch: `statements.lock`, `models.lock`, `core/`, `eval/cheats/`, `.github/`, workspace pins
checks: build, imports, imports --policy, imports-test, mitos-lint-test, lock --check, accept-toy, cheats
budget: 3 iterations · 3h wall · 250k tokens
escalation: hint → stronger model → split table from reader migration

## Context

Part of [#595](https://github.com/kitimark/mitos/issues/595). The design is [#650](https://github.com/kitimark/mitos/issues/650). The Libraries section landed in [#716](https://github.com/kitimark/mitos/pull/716).

## Design

depth: build
revisit_when: none
modules: `Imports` owns data and classification; `ImportsCli` owns parsing, directory traversal, the vendor-name scan, and CLI status. `Surface` and `Accept` consume the same roots without importing the CLI.
types: `Layer`, `Layer.allowed`, `Reach`, `Row`, `Closure`
statements: `Layer.mem_all`, `closed_never_package`, `layerOf_surface_of_mem`, and `layerOf_unreadable_of_spec`. A static guard keeps Mitos roots out of gate rows.
reuse: `Lint.headerSyntax`, `Lint.importRules`, `Surface.surfaceClosure`, `relativeTo`, `leanFiles`, Lean's import environment.
library: none. The policy stays on Init so Base and the other gate modules can read it without a cycle. Readers use their existing Lean and gate dependencies. ML-C0a is already merged.
fixtures: Base and vendor package refusals; Challenge closed to packages and implementation but open to Core; component lookalikes; closed surface root and closure failures; exact policy output and exit 2 on unknown arguments; proof/spec Batteries accept cases; dynamic Base closure check for Lean.Elab and Lean.Meta.
cut_line: The table, CLI, readers and regressions ship together. Resolver spec and Proofs gain Batteries beside Mathlib. Impl, seam and gate stay closed to packages. The plugin and examples rules stay closed.
deferrals: ML-C5a ([#656](https://github.com/kitimark/mitos/issues/656)) opens Impl; ML-C6 ([#658](https://github.com/kitimark/mitos/issues/658)) opens seam and gate; ML-C8 ([#661](https://github.com/kitimark/mitos/issues/661)) changes library policy for judged submissions.
owner_decisions: Apply the defaults in #650: Batteries wherever Mathlib is allowed, no library in Base or vendor, Challenge takes Core but not Impl, and a closed plugin surface.

## Threat model

In scope: wrong allowed roots or row precedence, a failed closure accidentally widening the spec, prefix lookalikes, duplicate policy at migrated consumers, breaking verdict/status behavior, or widening the vendored-name boundary. The import table is a direct-import policy, not a general dependency solver. Outside scope: transitive package reach outside the surface/Base checks, library semantic adequacy, and later rows that broaden package access.

## Done when

- [ ] All affected checks pass; lock files are untouched.
- [ ] `imports` returns zero violations and `imports --policy` prints all 12 rows.
- [ ] The parity grid shows only the seven controlled path changes after excluding the intended Batteries addition.
- [ ] No `sorry`, no new axioms.
- [ ] Run-log record written.
