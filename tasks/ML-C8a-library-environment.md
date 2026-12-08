# ML-C8a: The library environment, door closed

phase: 3
goal: The gate has the library prelude, the generated pin and the store check, and `libraries --check` holds them together in CI, while no checked file and no judged plugin or model may import the prelude.
statement: none locked (gate task). New gate theorems `MitosGate.Imports.no_layer_admits_prelude`, `MitosGate.LibraryLint.policyProblems_eq_nil` and `MitosGate.LibraryLint.diffLines_eq_nil`.
touches: `gate/MitosGate/LibraryPolicy.lean` (new), `gate/MitosGate/LibraryLint.lean` (new), `gate/MitosGate/LibraryCli.lean` (new), `gate/LibraryPin.lean` (new), `gate/library-pin.txt` (new, generated), `gate/libraries-test.sh` (new), `gate/MitosGate/Imports.lean`, `gate/MitosGate/ImportsCli.lean`, `gate/Main.lean`, `gate/imports-test.sh`, `core/Mitos/Library.lean` (new), `docs/process.md`, `plan/phase-3.md` (ML-C8a in two PRs: the owner-merge count, the longest chain's owner merges and the `.github/` writers), `tasks/ML-C8a-library-environment.md`, `ops/runs/2026-12-08/ML-C8a-builder-1.json`
must_not_touch: `statements.lock`, `models.lock`, `core/Mitos/Core.lean`, `core/Mitos/Core/`, `core/Challenge/`, `core/comparator.json`, `core/lakefile.toml`, `gate/MitosGate/Lint.lean`, `gate/MitosGate/Lock.lean`, `gate/MitosGate/Accept.lean`, `gate/MitosGate/Sandbox.lean`, `eval/cheats/`, `.github/`, `examples/`
checks: build, imports, `gate/imports-test.sh`, `gate/libraries-test.sh`, `lake exe mitos-gate libraries --check`, lock (`--check` unchanged), cheats (whole corpus, the table equal to the base's)
budget: 4 iterations · 6h wall · 400k tokens
escalation: hint → automation → stronger model → pair → split (pin and check / judging directory) → revisit with the owner

## Context

[#704](https://github.com/kitimark/mitos/issues/704) (ML-C8a), row 2 of the ML-C8 design [#661](https://github.com/kitimark/mitos/issues/661), plan row P3-M1. The owner ruled on 7 Dec 2026 that plugins and models may use Mathlib (`plan/phase-3.md`, questions 2 and 3, rulings A to E): a judged file reaches it through one prelude, `import Mitos.Library`. The door opens for plugins at ML-C8c ([#706](https://github.com/kitimark/mitos/issues/706)) and for models at ML-C8d ([#707](https://github.com/kitimark/mitos/issues/707)). This row builds the environment with the door still closed. ML-C6 ([#909](https://github.com/kitimark/mitos/pull/909)) made the gate link Mathlib and Batteries (ruling C), which is why the pin is written in a clean `lean` process.

#704's design was written at v4.35.0 against a scratch build of the program's end state. This file reconciles it with `main` at ad231d5 and names each deviation.

## Design

depth: build. Built and run locally on Lean 4.36.0, Mathlib `v4.36.0` (`fc4f59e`), the gate as ML-C6 left it. Each number is from one run.
revisit_when: re-check when ML-C7 (#659) merges: the prelude gains `Batteries.Data.String.Lemmas` if the spec then imports it (one policy line and `libraries --write`).
modules:
- `gate/MitosGate/LibraryPolicy.lean` (new, 42 lines): the hand-written policy. `preludeImports`, `Reviewed`, `hooks` (14, each with its `reviewerFinding`), and a `#guard` that no name is listed twice. It imports nothing.
- `gate/MitosGate/LibraryLint.lean` (new, 221 lines): the facts. `Envs`, `loadWithInitializers`, `Tables.read`, `Hook`, `HookTable`, `hookTables` (the 13 keyed tables, each named by its attribute, with a `#guard` on the 13 names), `hooksOf` (a fold over `hookTables`), `environmentPinLines`, `generatePin`, `Pin`, `toolchainHooks`, `policyProblems`, `diffLines`, the two theorems and their fixtures. It imports `Lean`, `MitosGate.Imports`, the policy and `MitosGate.Util` only, so the clean process loads no library.
- `gate/LibraryPin.lean` (new, 20 lines): prints the pin under `lake env lean --run`. Its `#eval` fails when its own import closure holds a module outside `Init`, `Std`, `Lean` and `MitosGate`.
- `gate/MitosGate/LibraryCli.lean` (new, 75 lines): `libraries --write` and `--check`. The check compares `core/Mitos/Library.lean` with one `import` line for each module of `LibraryPolicy.preludeImports`, the one list the clean process also imports.
- `gate/Main.lean`: the `libraries` arm, and a `#guard` that gate 0's prefix rule for a model's examples module (`Accept.underAny`) refuses the prelude for the roots of every layer.
- `gate/library-pin.txt` (new, 1412 lines): generated, never edited by hand.
- `gate/MitosGate/Imports.lean`: `preludeModule`, `preludeFile`, the layer `library` (`libraryRoots`) for `core/Mitos/Library.lean`, `no_layer_admits_prelude`. The `plugin` row is unchanged: the door is closed.
- `gate/MitosGate/ImportsCli.lean`: a `#guard` that `Lint.moduleAllowed`, the prefix rule gate 1 and the imports check apply, refuses the prelude for every layer.
- `core/Mitos/Library.lean` (new): the prelude, imports only.
- `gate/libraries-test.sh` (new): `libraries --check` and `--write` on a scratch copy of the root; `gate/imports-test.sh`: the prelude's own row and every layer and a plugin refusing it.
types:
- `structure Reviewed where name : Lean.Name; reviewerFinding : String`
- `structure Envs where base lib : Environment`
- `structure Tables where attrs options : Array Name; derive : Array (Name × Nat)`
- `structure Hook where table : String; kind decl «module» : Name; scope : Option Name; toolchain : Bool`
- `structure HookTable where name : Name; entries : Environment → (Name → Bool) → Array Hook`
- `structure Pin where lines : Array String`
- `def generatePin (toolchain manifest : String) : IO String`
- `def policyProblems (hooks : List LibraryPolicy.Reviewed) (pin : Pin) : List String`
statements:
- `theorem no_layer_admits_prelude (l : Layer) : preludeModule ∉ l.allowed ∧ "Mitos" ∉ l.allowed`
- `theorem policyProblems_eq_nil : policyProblems hooks pin = [] ↔ (∀ p ∈ toolchainHooks pin, p.1 ∈ hooks.map (·.name)) ∧ ∀ r ∈ hooks, ∃ p ∈ toolchainHooks pin, p.1 = r.name`
- `theorem diffLines_eq_nil : diffLines was now = [] ↔ (∀ l ∈ was, l ∈ now) ∧ ∀ l ∈ now, l ∈ was`
reuse: `Imports.lean`'s table and `Lint.syntaxEnv` (gate 1's loader); `Util.sha256`, `Util.runOutput`, `ciLine`; Lean's `KeyedDeclsAttribute` module entries (`PersistentEnvExtension.getModuleEntries`), `attributeExtension`, `getOptionDecls`, `Elab.derivingHandlersRef`, `Parser.getSyntaxNodeKinds`, `Parser.getTokenTable`.
library: none in the gate code, on purpose. `LibraryLint.lean`, `LibraryPolicy.lean` and what they import must stay library-free, because the clean process loads them, so they use `Lean` and `Init` only; `policyProblems_eq_nil` and `diffLines_eq_nil` are proved from `Init`'s `List` lemmas. The file this row adds to core, `core/Mitos/Library.lean`, is nothing but library imports: `Mathlib.Basic.ExistsUnique`, `Mathlib.Data.List.Nodup`, `Mathlib.Data.Set.Operations`.
fixtures:
- `#guard`s in `LibraryLint.lean`: `hookDecl` on a toolchain, a scoped library and a non-hook line; `policyProblems` on the real `hooks` against a pin of exactly those (no problem), with the first entry dropped (that entry is reported), with a stale entry, and with a library-kind hook (needs no entry); `diffLines` on two lists.
- `#guard` in `LibraryLint.lean`: `hookTables` names exactly the 13 tables, so deleting one fails the build.
- `gate/libraries-test.sh`: 13 cases, among them a pin that is not what the packages give, an unlisted toolchain hook, a stale `hooks` entry, a forged `base-kinds` line (the leak check), a prelude that is not the policy's import lines, a `LibraryPin.lean` that imports a library module directly, one that reaches Batteries through a gate module (`MitosGate.DecideList`), one that imports `Mathlib.Tactic.Linter.DirectoryDependency` (whose closure holds no other library module, so the refusal names it), and a clean process that exits 1.
- `gate/imports-test.sh`: the prelude may import the libraries and not `Lean` or `Mitos.*`; nine files of eight layers (spec, surface, impl, proofs, challenge, gate, base, vendor, seam) and a plugin (gate 1, `import:root`) may not import the prelude; `--policy` prints 13 rows. A model's examples module is judged by gate 0's `examplesLayout`, not by the imports check, so the `#guard` in `gate/Main.lean` pins it.
- A negative run of `libraries --check` with the `calc` entry dropped from `hooks`, in the PR body.
threat_model:
- In scope, each refused by `libraries --check` (in CI through `gate/libraries-test.sh`):
  1. A `gate/library-pin.txt` that is not byte for byte what the clean process prints for the built packages, the toolchain and `core/lake-manifest.json`: stale after a bump, or edited by hand.
  2. A library macro or elaborator on a toolchain syntax kind, in one of the 13 tables of `hookTables`, from a module the prelude loads, that `hooks` does not name; and an entry of `hooks` that names no such handler (`policyProblems`, characterized by `policyProblems_eq_nil`).
  3. A `core/Mitos/Library.lean` that is not one `import` line for each module of `LibraryPolicy.preludeImports`.
  4. A library entry that reaches the tables the Mathlib-linked gate builds environments from, as gate 1 loads them: the gate's own `modules`, `base-kinds`, `base-tokens` and `hook` lines must be the clean process's (`diffLines`, characterized by `diffLines_eq_nil`).
  5. A clean process that loads a library module itself (`gate/LibraryPin.lean`'s `#eval`).
- In scope, refused by the imports check and gate 1: an import of the prelude from any layer of `core/` or `gate/` and from a judged plugin or model (`no_layer_admits_prelude`, the `ImportsCli` `#guard` on the prefix rule, `gate/imports-test.sh`).
- Out of scope:
  1. Library handlers outside those 13 tables: delaborators, unexpanders, formatters and parenthesizers, linters, simprocs, code actions, `csimp` and deriving handlers (the pin records deriving classes and handler counts; nothing reviews them yet). A file reaches them only through syntax or attributes that ML-C8c's rules close, and no judged file may import the prelude before ML-C8c (plugins) and ML-C8d (models).
  2. Whether a listed hook is harmless: each `reviewerFinding` is a reading, and the owner reads all 14.
  3. Library syntax, token overloads, attributes, options and commands a library-mode file may write: ML-C8c (`kinds`, `refused`, the `overload` census).
  4. Compiled code that the kernels did not see (`implemented_by`, `extern`): ML-C8b (#705).
  5. Judging with the libraries: the judging directory, gate 0's pin and store checks, the store's integrity, the author sandbox's view of the packages, the record's library line and the library cases. That is ML-C8a part 2 (below, [#919](https://github.com/kitimark/mitos/issues/919)); in this PR no judgment changes.
  6. The toolchain's own tables and the pinned libraries' initializers, which the clean process and `--check` run: the gate links that code already (ML-C6).
- `hookDecl` and `Pin.parse`, which split strings, have fixtures and no theorem: the kernel does not reduce `String.splitOn` (deviation 6), and both fail closed, since a line they misread names no listed declaration and is reported.
- Compiled code: the theorems and fixtures read the kernel definitions of `policyProblems`, `diffLines` and `hookDecl`. None of them has `implemented_by`, `extern`, `init`, `csimp`, or a `partial` or `unsafe` body; `loadWithInitializers` and `hooksOf` read Lean's tables through compiled toolchain code, which `libraries-test.sh` exercises.
cut_line: ships the prelude, the policy with its 14 `hooks`, the pin, `libraries --write` and `--check`, the prelude's import row and its refusal everywhere, and the check in CI through the gate suite. It changes no judgment and opens nothing. Everything that judges with the libraries moves to part 2 (deferrals).
deferrals:
- **The split.** #704 is too big for one reviewable PR once reconciled with `main`: the judging directory changes `Accept.lean` and `Sandbox.lean`, moves every record, and needs 29 cases whose verdicts without lint can only be measured with that directory. This PR is part 1 (pin and check); part 2 is the library judging directory, from #704's own escalation order. Part 2 is [#919](https://github.com/kitimark/mitos/issues/919), as reconciled with `main`:
  - Gate 0, for a judgment in library mode (a judged file whose imports reach `Mitos.Library`): the pin's `toolchain` and `manifest` lines name `lean-toolchain` and the SHA-256 of `core/lake-manifest.json`, its `prelude` lines are the policy's, the store holds each prelude module's `.olean`, and the prelude file is the policy's text. A stale pin is a gate 0 failure that names `libraries --write`.
  - The judging directory of a library-mode judgment: a lakefile with core's `require` lines and `packagesDir = "packages"`, core's manifest under the judging project's name, the prelude file, and `packages/` as an empty mount point. `lake comparator` runs under one more `bwrap --dev-bind / / --ro-bind <store> <dir>/packages`, so the comparator's own sandbox, whose binds are recursive (Lake's `buildSandboxArgs` binds the project directory read-only), sees the store read-only. No `cp -al`: it fails with `EXDEV` when the judging directory and the store are on two mounts, as in the author sandbox.
  - The author sandbox (`gate/MitosGate/Sandbox.lean`, `AuthorPaths.fixedBinds`) binds `core/.lake/packages` read-only.
  - The record carries the pin's `manifest` line (P3-M1's `mathlib_rev` gap), which moves both records in `examples/acme/accepted/` once.
  - The cases: the 27 library cases of #704 with `full=1` and their measured `comparator_only=`; `judge_package_swap`, gate 0 (proposed: a workspace whose `lake-manifest.json` pins a package at another revision than `core/lake-manifest.json` is REJECTED@0 in library mode); the stale-pin case, as a gate test, because the corpus always runs against the repository's pin, which CI keeps current.
- `core/lakefile.toml` builds no target that holds `Mitos.Library`: in this part nothing needs it built, because the clean process imports the policy's list and `--check` compares the file with that list. Part 2's judging directory builds it in the sandbox.
- `.github/scripts/bump-lean.sh` does not run `libraries --write`; a bump PR it makes fails `gate/libraries-test.sh` until someone runs it. Filed in this PR's follow-up issue, [#920](https://github.com/kitimark/mitos/issues/920).
- From #704: `kinds := []` and `refused := []` are not added here; ML-C8c adds them with the rules that read them, and the `#guard`s on them with them.
owner_decisions:
- #661 owner calls 1 (one door), 3 (the prelude), 12 (a committed pin written by a clean `lean` process) and 14 (Mathlib's `calc` widget accepted, one of the 14 `hooks`): built at their defaults, call 3 adapted to `main` (three lines, below).
- #661 owner call 15 (do `core/Mitos/Library.lean` and the pin need `spec-approved`?): open. Under the rules on `main` neither path needs the label (`.github/scripts/ci-trust.sh`, `SPEC_RE`), so this PR does not stop for it. The default proposes the rule; the rule change itself is the owner's, for a rules PR.

### Deviations from #704's design

1. **The prelude has three lines**, the library modules the spec (`core/Mitos/Core/`) imports on `main`: `Mathlib.Basic.ExistsUnique`, `Mathlib.Data.List.Nodup`, `Mathlib.Data.Set.Operations`. #704 had `Mathlib.Data.List.Dedup`, which on `main` only `core/Mitos/Proofs/` imports, and `Batteries.Data.String.Lemmas`, which waits for ML-C7 (#659, open). The gate's own build (`needs = ["mitos-core/+Mitos.Core.Spec:olean"]`) builds all three in the store, so the check needs no other build.
2. **The leak check uses gate 1's loader.** The gate side loads `Init` and `Std` with `Lint.syntaxEnv`, initializers enabled, as gate 1 does since ML-C6, and the prelude's modules the same way. Measured on the gate as it is now: the gate process and the clean one give the same 2441 modules, the same 2096 syntax kinds and 464 tokens (by digest) and the same 382 hooks. Their process tables differ: 296 attributes, 875 options and 18 deriving classes in the gate, 206, 690 and 15 in the clean process. So `attr`, `option` and `derive` come from the clean process only.
3. **Hooks: 13 tables, every library entry.** #704 read four tables (macro, term, command, tactic). Lean 4.36.0 dispatches a file's syntax through nine more keyed tables (`doElem_elab` of the new `do` elaborator, `doElem_control_info`, `try_tactic`, `grind_tactic`, `sym_simproc`, `sym_dsimproc`, `sym_discharger`, `quot_precheck`, `inductive_elab`), so `hookTables` names all 13 and `hooksOf` reads each. Each `hook` line says whether its kind is a toolchain kind. The pin lists 382 hooks; the 14 on toolchain kinds are exactly #704's 14 at v4.35.0 (8 Qq macros, the structure-instance spread, 4 binder-predicate macros, the `calc` widget). The other 368 are on library kinds, which no file may write before ML-C8c.
4. **Pin format.** `derive` and `lib-derive` lines carry the class's handler count, so a library that adds a handler to a class the toolchain derives shows. `base-kinds` and `base-tokens` carry the count and the SHA-256. No `overload` lines (ML-C8c). `generatePin` takes no store path: the clean process runs under `lake env`, whose search path is the workspace's `packagesDir`, `core/.lake/packages`.
5. **CI without a workflow edit.** #704 added a step to `ci.yml`, and its comment moved it to `.github/scripts/ci-lane.sh` after #902. Instead, `gate/libraries-test.sh` runs `libraries --check` on copies of the committed pin, prelude and launcher as its first case, and `gate-tests.py` runs every tracked `gate/*-test.sh` in CI's `gate_tests` lanes. So this PR edits nothing under `.github/`.
6. **The theorem's form.** The kernel cannot reduce `String.splitOn` (tried: `decide` gets stuck), so `no_layer_admits_prelude` states that no layer names `Mitos.Library` or `Mitos` as a root, and a `#guard` in `ImportsCli.lean` checks the prefix rule itself (`Lint.moduleAllowed`) for every layer.

### Checks run

| Check | Result |
|---|---|
| `lake build mitos-gate` | 1861 jobs, built |
| `lake exe mitos-gate libraries --write` | the same pin as a first run of the clean process; 7.1 s |
| `lake exe mitos-gate libraries --check` | `libraries: OK`; 10.4 s |
| the same with the `calc` entry dropped from `hooks` | exit 1, `unlisted library handler on a toolchain kind: hook toolchain tactic Lean.calcTactic Lean.Elab.Tactic._aux_Mathlib_Tactic_Widget_Calc___elabRules_Lean_calcTactic_1 Mathlib.Tactic.Widget.Calc` |
| `bash gate/libraries-test.sh` | 13 passed, 0 failed |
| `bash gate/imports-test.sh` | 106 passed, 0 failed |
| `lake exe mitos-gate imports` | 0 import violation(s) |
| `lake exe mitos-gate lock --check` | up to date (263 declarations) |
| `lake exe mitos-lint-test` | all 269 cases behave as expected |
| `lake exe mitos-gate cheats --jobs 3 --timeout 900` | at d4846cd: all 59 cases behave as expected, 118 runs in 755 s: the table is the `expect` table, which this PR does not change. The pre-PR review's fixes after it change no judging code |

## Done when
- [x] all `checks` pass locally
- [x] no `sorry`, no new axioms (the module's `#eval` scans the three theorems)
- [x] each in-scope function of `threat_model` has its characterizing theorem, proved
- [x] run-log record written (ops/runs/)
