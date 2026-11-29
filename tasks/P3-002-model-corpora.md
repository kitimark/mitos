# tasks/P3-002-model-corpora.md

phase: 3
goal: Each model says which files it reads (`reads`), and its corpus sits under `Models/<M>/Corpus/`, pinned file by file in `models.lock`, so gate 7 can judge a plugin on bytes the owner reviewed.
statement: none in statements.lock (no core change). No new gate theorem: `#guard` cases pin the lock check until #595 step 6. Model theorems `Models.GoMod.reads_*` (9, moved) and `Models.ToyRequire.reads_cases` (moved), pinned through models.lock
touches: examples/acme/Models/GoMod.lean (reads and its theorems only), examples/acme/Models/ToyRequire.lean (reads and its theorem only), examples/acme/Models/GoMod/Corpus/ (new), examples/acme/Models/ToyRequire/Corpus/ (new), examples/acme/models.lock, examples/acme/accepted/GoMod.json, examples/acme/accepted/ToyRequire.json, gate/MitosGate/Accept.lean (LockedModels, regularFiles moved above modelFiles, modelFiles, isModule, corpusLeanError, fileError, entryError, lockErrors, lockCheck and their #guard cases, the lock check in provenance), gate/Main.lean (the two strings of lockModels), gate/LintTest.lean (the toy-workspace copy in ciLog), gate/MitosGate/Util.lean (delete copyLeanTree), eval/cheats/corpus_case_tamper/ (new), eval/score/Score.lean (imports, factsOf and its two theorems), eval/score/Score/GoMod.lean, docs/process.md (the models.lock row of the lock table, the gate 0 cell of the gates table, two sentences of the cheat corpus section), tasks/P3-002-model-corpora.md, ops/runs/<UTC date>/P3-002-builder-<attempt>.json
must_not_touch: statements.lock, core/, each model's Holds and every other declaration of the model modules, examples/acme/Models/*/Examples.lean and Adequacy.lean, examples/acme/Plugins/, eval/diff/, the other cases in eval/cheats/, .github/, plan/, the rest of gate/
checks: build (root `lake build`; `lake build` in examples/acme; `lake --dir eval/score build`), imports (`lake exe mitos-gate imports`), lock (`lake exe mitos-gate lock --check`, unchanged at 262 declarations at c452243), models lock (`lake exe mitos-gate lock-models --workspace examples/acme --check`), lint-test (`lake exe mitos-lint-test`), runlog-test (`bash gate/runlog-test.sh`), accept-toy and accept-gomod at the head with `.github/scripts/accept-plugins.sh --record`, cheats (`lake exe mitos-gate cheats`, all cases in CI; locally corpus_case_tamper, model_tamper, lock_duplicate_path and the model_approved=yes cases), the red-before mutant run of corpus_case_tamper, scorer (`lake --dir eval/score exe mitos-score eval/fixtures/<toy|gomod|chain>`, bytes equal to main), corpus (the one-off `check-corpora.sh --online` and `model-vs-expected.sh` from the builder's brief, not committed), lake check and `lake comparator --paranoid` in CI, run-log check
budget: 2 iterations · 5h wall · 3M tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context
- Plan row P3-002 in `plan/phase-3.md:236`, issue #663. Class B: the owner merges it, with
  `spec-approved` (`gate/`, `eval/cheats/`, `docs/process.md`, `models.lock`). Wave W1. Its Paths
  row is `:336`. The corpus format is `:261-272`. Shared files are `:350-378`.
- P3-008 merged in #691. Its contract is `tasks/P3-008-oracles.md` on `main`. This row writes the
  GoMod and ToyRequire `expected.tsv` in that file's byte form. GoMod is in P3-008's
  `notRefreshed`: its rows come from the `module.json` files that `eval/diff --refresh` writes.
- #328 holds the two GoMod triage lines. #595 step 6 (in its comment of 2026-11-28; the body has
  4 steps) is where gate theorems with Mathlib come. Its row is ML-C6 (#658), which opens the
  gate to the libraries.
- Rows that build on this one: P3-005, P3-006, P3-007, P3-009, P3-010 to P3-012, P3-016.
- **Neighbour: ML-C8d (#707).** It is a later row of the Mathlib program. It adds `library` and
  `meaning` lines to `models.lock`, only for a model that imports the library prelude, and it
  rebases on this row. So this row keeps the hash lines as one block in `sha256sum` form, as on
  `main`. It keeps one parser, `Accept.lockEntries`, which rejects every line that is not a hash
  line (`models.lock has a malformed line: …`), and adds no second parser or lock reader. It keeps
  `lockEntries_renderLock` (the round-trip theorem on `main`) unchanged. It adds no line-kind sum
  type: with one kind it would be speculative, and ML-C8d adds it with its two new kinds.
- The design came from two independent candidates and a blind judge. The base is candidate 1.
  The root's synthesis added grafts from candidate 2 and changes that neither candidate had. This
  file is the merged design. Where the synthesis and the base differ, the synthesis wins.
- When the build may start: rows that touch `gate/` start after the Phase 2 review (#702), which
  is the owner's (`plan/phase-3.md:59-65`). This task file may land before that. The build PR is
  the owner's merge, with `spec-approved`.

## Design
depth: build. The base sketch is the whole change before the grafts: 56 files at f966e9b. All of
its Lean type-checked, with no `sorry`. The grafts below are not in the sketch.

revisit_when: none. P3-008 merged in #691, and its contract is `tasks/P3-008-oracles.md`. Re-read
P3-006's design before this row merges, because gate 7 reads `Inputs.models.data` and `<ns>.reads`.

modules: one topic per file. Line counts are the sketch's, before the grafts.
- `examples/acme/Models/GoMod.lean`: the GoMod model. It gains `reads` and the 9 `decide`
  theorems, moved from `eval/score/Score/GoMod.lean`. +23 lines, 174 in all (151 at c452243; P2-006
  budgeted 150, and the excess is these theorems).
- `examples/acme/Models/ToyRequire.lean`: the toy model. It gains `reads` and `reads_cases`, moved
  from `eval/score/Score.lean`. +7 lines, 61 in all.
- `examples/acme/Models/<M>/Corpus/`: data, one corpus per model. The plan's format plus
  `licences/`, filled from `eval/diff/cases/` for GoMod.
- `gate/MitosGate/Accept.lean`: gate 0 owns the models lock. `regularFiles` moves above
  `modelFiles`, unchanged. `modelFiles` walks every regular file. `isModule` splits modules from
  data. `corpusLeanError`, `fileError`, `entryError`, `lockErrors` and `lockCheck` sit right after
  `lockEntries_renderLock` and copy its layout. The sketch was +122 lines net, with the four
  proofs that this design drops.
- `gate/Main.lean`: `lock-models` says "files", not "models". 2 strings and 1 doc line.
- `gate/LintTest.lean`: the CI-log test copies the whole toy `Models/` tree with
  `CheatsRun.copyTree`, so gate 0 sees the corpora. 1 line (`:476` at c452243).
- `gate/MitosGate/Util.lean`: `copyLeanTree` goes; it has no caller left. −5 lines.
- `eval/score/Score.lean`, `eval/score/Score/GoMod.lean`: the scorer calls the models' `reads`.
  −25 lines net.
- `eval/cheats/corpus_case_tamper/`: the new case. Its layout copies `eval/cheats/model_tamper/`.
- `docs/process.md`: 3 places, listed in `touches`.
- `examples/acme/models.lock`, `examples/acme/accepted/*.json`: generated, never edited by hand.

types:
- `structure LockedModels where private mk :: model : String; files : Array (String × String); data : Array (String × String); lock : String`.
  `data` is new: every file under `Models/` that is not a module, with its path and text.
- `Accept.regularFiles (dir : System.FilePath) (rel : String := "") : ExceptT String IO (Array String)`:
  as on `main` (`Accept.lean:513` at c452243), moved, unchanged.
- `Accept.modelFiles (workspace : System.FilePath) : IO (Array (String × String))`: now every
  regular file under `Models/`, with its path relative to the workspace and its text, sorted by
  path. It reads `Models` itself with `symlinkMetadata`. Absent: no files, as on `main`. A
  directory: it walks it with `regularFiles (workspace / "Models") "Models"`. Anything else: the
  same "is neither a regular file nor a directory" error. An error of the walk becomes an
  `IO.userError`, so gate 0 reports it as an I/O error. A file that is not UTF-8 throws, as now.
- `Accept.isModule (path : String) : Bool`: the extension is `lean`.
- `Accept.corpusLeanError (path : String) : Option String`: an error when the path is a `.lean`
  file and a directory component at index 2 or deeper is `Corpus` (index 0 is `Models`). So
  `Models/A/Corpus/cases/x.lean` and `Models/A/Sub/Corpus/x.lean` are errors, and
  `Models/Corpus/Examples.lean` (a model named Corpus) is not.
- `Accept.fileError (listed : List (String × String)) (e : String × String) : Option String`
- `Accept.entryError (actual : List (String × String)) (e : String × String) : Option String`
- `Accept.lockErrors (actual listed : List (String × String)) : List String`
- `Accept.lockCheck (lock : String) (actual : List (String × String)) : List String`
- `Models.GoMod.reads (path : String) : Bool`, `Models.ToyRequire.reads (path : String) : Bool`
- In `provenance`: `files ← modelFiles`; `modules := files.filter (isModule ·.1)`; the model file
  is looked up among `modules`; each path's `corpusLeanError` is an error; `actual ← files.mapM`
  (path, `sha256` of the text); `errs := errs ++ lockCheck lock actual`;
  `data := files.filter (!isModule ·.1)`; the result carries `files := modules` and `data`.

statements:
- No hand proofs in the gate. `lockCheck` and `lockErrors` stay pure, pinned by the `#guard` cases
  below. The plan (`:206`, `:225`) says a gate theorem waits for #595 step 6 and gets `#guard`
  cases until then. The owner's Mathlib rule 1 says no hand proof where the library should give
  it. The statement for later is in `deferrals`.
- Moved, unchanged: `Models.GoMod.reads_root`, `reads_nested`, `not_reads_longer_name`,
  `not_reads_backup`, `not_reads_directory`, `reads_testdata`, `reads_dot_directory`,
  `reads_underscore_directory`, `reads_under_testdata`; `Models.ToyRequire.reads_cases`.
- Restated: `Score.factsOf_chain` and `Score.factsOf_unclaimed`, over the models' `reads`.

reuse: `Accept.lockEntries` and `lockEntries_nodup` (the parser and its distinct-paths theorem),
`Accept.renderLock` and `lockEntries_renderLock` (unchanged: `lock-models` still writes what gate 0
parses), `Accept.regularFiles` (the judging directory's walk), `CheatsRun.copyTree` (the cheat
runner's copy, now also LintTest's), `Util.sha256`, `relativeTo`; the rule of
`Diff.Keys.ofGoJson` for the GoMod keys; `eval/diff/cases/`, `pins.tsv`, `triage.tsv` and
`licences.tsv` as the GoMod source.

library: no touched Lean file imports Mathlib or Batteries, none keeps an own definition where a
  library has one, and the row waits for no refactor-first row. Each name below was read in the
  sources at the pins (Lean v4.35.0; Mathlib 56a0058 and Batteries 66e4691, as
  `core/lake-manifest.json` pins them), not built. Per file, at c452243:
- `examples/acme/Models/GoMod.lean`, `examples/acme/Models/ToyRequire.lean`: no library. Models
  stay package-free until the ML-C8 rows (#704 to #707) land (`docs/process.md:193`), and gate 1
  takes a model's imports only from `Init`, `Std`, `Mitos.Core` and `Models`
  (`Accept.pluginImports`, `gate/MitosGate/Accept.lean:24`, read for models at `:336`). `reads`
  is `==` and `List.isSuffixOf` (`Init/Data/List/Basic.lean:1195`) on `List Char`, and its
  theorems are `decide`.
- `gate/MitosGate/Accept.lean`: no library. The gate layer may import only `Init`, `Std`, `Lean`
  and `MitosGate` (`gateImports`, `gate/MitosGate/Imports.lean:17`) until ML-C6 (#658, #595
  step 6) opens it. The new code is I/O and message builders over toolchain names
  (`System.FilePath.symlinkMetadata`, `Init/System/IO.lean:1156`; `List.lookup`,
  `Init/Data/List/Basic.lean:1826`), and it adds no theorem: the lock check has `#guard` cases,
  and its statement waits (`plan/phase-3.md:206`, `:225`; see deferrals). Kept unchanged:
  `listedTwice`, with `listedTwice_eq_none` as its bridge to the toolchain's `List.Nodup`
  (`Init/Data/List/Basic.lean:1399`). Mathlib has only the `Prop` `List.Duplicate`
  (`Mathlib/Data/List/Duplicate.lean:31`, with `List.exists_duplicate_iff_not_nodup` at `:119`),
  and gate 0's message needs the path that is listed twice. `lockEntries_nodup` and
  `lockEntries_renderLock`, also kept, prove from toolchain lemmas such as
  `List.splitOn_append_cons_self_of_not_mem` (`Init/Data/List/SplitOn/Lemmas.lean:191`). They
  are among the gate's own list lemmas that ML-C9 (#660) audits after ML-C6.
- `gate/Main.lean`, `gate/LintTest.lean`, `gate/MitosGate/Util.lean`: no library. Two strings
  and a doc line, one copy call (`CheatsRun.copyTree`, `gate/MitosGate/CheatsRun.lean:66`) and
  one deleted helper; no definition or proof is added.
- `eval/score/Score.lean`, `eval/score/Score/GoMod.lean`: no new library import. `eval/` has no
  import rule (`plan/phase-3.md:209`), and both files already reach `Mathlib.Data.List.Nodup`
  and `Mathlib.Data.Set.Operations` through `Mitos.Core.Spec` (`core/Mitos/Core/Graph.lean:2-3`).
  The restated `factsOf_chain` and `factsOf_unclaimed` are `simp` over the branches of `factsOf`
  and need no library lemma.
- Refactor first: the row's own. Commit 1 moves `Score.GoMod.reads` and `Score.readsToy` into
  the models before any new `reads` exists (`plan/phase-3.md:221-222`). No ML-C row must land
  first: the two layers that gain code, the gate and the models, are closed to the libraries
  until ML-C6 and ML-C8d (#707), and the scorer's dispatch has no library counterpart.

fixtures:
- `#guard` cases in `Accept.lean`:
  - `["Models/GoMod.lean", "Models/GoMod/Corpus/cases/zap", "Models/GoMod/Corpus/pins.tsv", "Models/GoMod/Corpus/.gitattributes"].map isModule == [true, false, false, false]`
  - `corpusLeanError` is `some _` on `Models/A/Corpus/cases/x.lean`, `Models/A/Corpus/x.lean` and
    `Models/A/Sub/Corpus/x.lean`, and `none` on `Models/A/Examples.lean` and
    `Models/Corpus/Examples.lean`.
  - `lockErrors` with all equal → `[]`.
  - A changed hash → `models.lock does not match the models: Models/A/Corpus/cases/x: FAILED`.
  - An unlisted file → `Models/A/Corpus/cases/y is not in models.lock`.
  - A listed missing file → `models.lock lists Models/A/Corpus/cases/z, which is not a file under Models/`.
  - `lockCheck "x\n" _` → `models.lock has a malformed line: x`.
- Hostile workspaces at gate 0, run once by the builder and pasted in the PR body: a symlink at
  `Models/ToyRequire/Corpus/cases/link` (`I/O error: Models/ToyRequire/Corpus/cases/link is neither a regular file nor a directory`);
  `Models/ToyRequire/Corpus` as a symlink (`I/O error: Models/ToyRequire/Corpus is neither a regular file nor a directory`);
  a FIFO under `Models/`; a non-UTF-8 case; a `.lean` file under `Corpus/`; an unlisted file; a
  deleted listed file.
- Cheat case `corpus_case_tamper` (full=0, comparator_only=reject@0). The red-before evidence is a
  mutant run (gate 0 comparing only `.lean` files, then reverted), pasted in the PR body.
- The existing cases `model_tamper` and `lock_duplicate_path` (still reject@0), and every
  `model_approved=yes` case (25 at c452243; the re-pin covers the corpora).
- The ToyRequire corpus (8 cases) and the GoMod corpus (13 cases). The one-off checks
  `check-corpora.sh --online` and `model-vs-expected.sh`, with their output in the PR body.
- The scorer's three fixtures, bytes equal to `main`.

cut_line: ships `reads` in both models, both corpora, the wider lock and its gate 0 check,
`LockedModels.data`, the cheat case, the docs and the re-recorded records. It does not judge a
corpus (P3-006), run a worker (P3-005), or check pins online in CI (P3-016). If a reviewer objects
to `LockedModels.data` with no reader yet, it is the one piece that can move to P3-006 without
changing anything else.

deferrals:
- To P3-006: gate 7 reads the corpus from `Inputs.models.data`, never from disk again. It reads
  `reads` as `_root_.<ns>.reads` from a module that imports only the model module, so a plugin
  cannot shadow it (a suggested cheat case: a plugin that declares `Models.ToyRequire.reads`). A
  model with no `reads` fails gate 7. 26 cheat cases overlay `Models/ToyRequire.lean` without
  `reads`, and four of them reach gate 7 today: `model_implemented_by`, `model_include_str`,
  `model_include_str_src` and `model_notation` (each `comparator_only=accept` at c452243). P3-006
  lists each `expect` line that moves. Gate 7 checks the corpus content: the headers, one
  `pins.tsv` row per case and the reverse, and `reads` on each path.
- To P3-005: the worker selects files with the same `<ns>.reads`.
- To P3-009: remove the two `rsc-quote` lines from the corpus's `triage.tsv` and from
  `eval/diff/triage.tsv` together.
- To P3-016: `eval/diff/check-pins.sh` reads `licences/<case>/` and `cases/<case>` from the GoMod
  corpus, and checks its `revision` and `licence` against `eval/diff/pins.tsv` and
  `licences.tsv`. The second copy of the cases goes. Until then the two copies are kept equal by
  hand (Shared files 7), and only P3-009 edits both.
- To #595 step 6: state and prove, with Mathlib, "the lock check passes exactly when the lock
  parses and lists every file under `Models/` with its hash, and nothing else"
  (`lockCheck lock actual = [] ↔ ∃ listed, lockEntries lock = .ok listed ∧ ∀ e, e ∈ actual ↔ e ∈ listed`).
- Minor follow-up: a CRLF toy case cannot be written, because the toy's keys would keep the CR,
  and P3-008's form bans control characters in keys.

owner_decisions:
- Settled by the plan (#616): corpora live under `Models/<M>/Corpus/`, and `models.lock` pins
  them; no new record field; the corpus format (`:261-272`); lint and the layout check read only
  `.lean` files; question 4 (gate 8 is his `spec-approved` on the model and corpus plus the
  verdict, yes); question 5 (`models.lock` pins the corpus and its triage, yes).
- The plan's own defaults, which hold until he answers: question 3 (models import no Mathlib) and
  question 9 (corpora are vendored).
- The root's defaults, not owner rulings, are in "Plan lines this design changes" and "Root
  defaults" below. An owner answer replaces a default.

mathlib: none applies, file by file in `library:` above. Models may not import Mathlib (plan
question 3, default no; `docs/process.md`, Libraries: package-free until the ML-C8 rows, #704 to
#707), and `gate/` may not until #595 step 6, ML-C6 (#658) (`gate/MitosGate/Imports.lean`,
`gateImports`). This row adds no proof to the gate, so it needs no library lemma. The moved model
theorems are `decide` proofs and use none. The lock-check statement waits for #595 step 6 (see
deferrals).

## Done when
- [ ] all `checks` pass locally
- [ ] no `sorry`, no new axioms
- [ ] run-log record written (ops/runs/)

## The contract later rows rely on

### `reads`

- Every model `Models.<M>.model` has, in the same module `Models/<M>.lean`,
  `def reads (path : String) : Bool`. Its full name is the model's name with `model` replaced by
  `reads`. A caller finds it by that name and nothing else.
- `path` is a file's path relative to its repository's root, components joined by `/`, with no
  leading `/` or `./`. `reads path` says whether the model is about that file. It is a total,
  computable function of the path alone. It reads no bytes; `Holds` says what the bytes mean.
- It lives in the model module, so `models.lock` pins it, model lint allows only its plain `def`,
  and the owner reviews it with the model (gate 8).
- `decide` theorems beside it pin it: at least one path it reads and one it does not.
- Callers: the scorer (`eval/score/Score.lean`), gate 7 (`reads` holds on each `pins.tsv` path),
  the worker and the runner (which files to extract). Gate 7 and the worker reach it from a module
  that imports only the model module.

### `models.lock`

- One line for each regular file under `<workspace>/Models/`, at any depth, whatever its name: 64
  lower-case hex digits of its SHA-256, two spaces, its path relative to the workspace, LF. Lines
  are sorted by path (Lean's `String` order, which is byte order). It is one block in
  `sha256sum`'s format.
- `lake exe mitos-gate lock-models --workspace <ws>` writes it, and `--check` compares. Nothing
  else writes it. Any change to it needs `spec-approved` (`ci-trust.sh`).
- Gate 0 is the check. It rejects a workspace when:
  - a file under `Models/` is missing from the lock, or has another hash;
  - the lock names a path that is not a regular file under `Models/`;
  - the lock names a path twice, has a malformed line, or is empty;
  - a file under `Models/` is not UTF-8 (an I/O error at gate 0);
  - anything under `Models/` is a symlink, FIFO, device or other non-regular entry, or `Models`
    itself is one (an I/O error at gate 0; a link can point outside the workspace);
  - a `.lean` file sits under a `Corpus/` directory (by its extension it would count as a module,
    and be linted and copied).
- `(cd <ws> && sha256sum --check models.lock)` is only a convenience, on a lock that gate 0
  accepted. It would read a path outside `Models/`, which gate 0 rejects.
- A file whose extension is `lean` is a model module. Lint, the layout check and the judging
  directory read the modules only (`Inputs.models.files`). Every other file is data
  (`Inputs.models.data`), with the text gate 0 checked.
- A record binds the whole lock through `models_lock_sha256`. There is no corpus field.
- After this row the lock has 51 lines: 7 model modules, 32 GoMod corpus files and 12 ToyRequire
  corpus files.

### A corpus directory `Models/<M>/Corpus/`

It holds exactly these. Gate 7 does not read `licences/` or `.gitattributes`.

- `.gitattributes`: one file at `Corpus/`, `* -text` and LF, 8 bytes. It covers the TSVs too.
- `pins.tsv`: line 1 is exactly `# case<TAB>path<TAB>repository<TAB>revision<TAB>licence (SPDX)`.
  Then one row per case, with 5 fields. `case` is a file name in `cases/`: lower-case letters,
  digits and `-`. That is narrower than P3-008's case rule, as P3-008 asks, and it is never
  `*.lean`. `path` is the file's path in its repository, as `reads` takes it. `repository` is
  `https://github.com/<owner>/<repo>`. `revision` is a full commit id (40 lower-case hex digits),
  with annotated tags peeled. `licence` is an SPDX id. A hand-written case has `-` in all three of
  repository, revision and licence.
- `cases/<case>`: the file's exact bytes, UTF-8. One file per `pins.tsv` row, and nothing else.
  For a pinned case, the bytes are `<path>` at `<revision>` of `<repository>`.
- `expected.tsv`: P3-008's byte form (`tasks/P3-008-oracles.md`). Line 1 is exactly
  `# case<TAB>fact kind<TAB>identity kind<TAB>key`. Fact kind is `provides` or `requires`. Every
  case is a case of `pins.tsv`. Identity kinds so far: `go-module` (GoMod) and `toy` (ToyRequire).
- `triage.tsv`: line 1 is exactly
  `# case<TAB>missing|extra<TAB>fact kind<TAB>identity kind<TAB>key<TAB>issue`. The second field
  is `missing` (a row of `expected.tsv` that the model does not give) or `extra` (a fact the model
  gives that `expected.tsv` lacks). `issue` is `#<n>`. A `missing` line is a row of
  `expected.tsv`.
- `licences/<case>/`: for each case with a repository, its licence files at the revision:
  `LICENSE`, and `NOTICE` when the repository has one. Hand-written cases have none.

Every `.tsv` is UTF-8 with LF line ends and a final LF, no CR, line 1 the header, then distinct
rows in `LC_ALL=C sort -u` order with exactly the header's field count. No field holds a TAB or
an LF.

### The ToyRequire corpus (by hand)

`pins.tsv`:

```text
# case	path	repository	revision	licence (SPDX)
deps	deps.toy	-	-	-
empty	empty.toy	-	-	-
ignored-lines	notes/ignored.toy	-	-	-
indented	indented.toy	-	-	-
nested	src/main.toy	-	-	-
no-final-newline	tail.toy	-	-	-
twice	twice.toy	-	-	-
unicode	lib/unicode.toy	-	-	-
```

`expected.tsv`:

```text
# case	fact kind	identity kind	key
deps	requires	toy	is-even
deps	requires	toy	left-pad
ignored-lines	requires	toy	pad
nested	requires	toy	left-pad
no-final-newline	requires	toy	left-pad
twice	requires	toy	left-pad
unicode	requires	toy	naïve-date
unicode	requires	toy	é
```

`triage.tsv` is the header line only.

| case | bytes | what it pins |
|---|---|---|
| `deps` | `require left-pad\nrequire is-even\nprovide app\n` | two requirements; `provide` is not one |
| `empty` | (0 bytes) | an empty file gives no fact |
| `ignored-lines` | `# require commented\n  require indented\nrequires plural\nrequire\nrequire pad\n` | a comment, an indented line, `requires` and a bare `require` give nothing; one row |
| `indented` | `  require left-pad\n` | a line must start with `require ` |
| `nested` | `# require commented-out\nrequire left-pad\n` | a comment is not a requirement; the path is in a directory |
| `no-final-newline` | `require left-pad` | the last line counts without LF |
| `twice` | `require left-pad\nrequire left-pad\n` | two facts, one row |
| `unicode` | `require é\nrequire naïve-date\n` (UTF-8) | keys are characters; rows sort by bytes |

### The GoMod corpus (from `eval/diff/`)

- `cases/<case>` is `eval/diff/cases/<case>/module.mod`, byte for byte.
- `licences/<case>/LICENSE` for each of the 13 cases, and `NOTICE` for grpc and prometheus, are
  the `eval/diff/cases/<case>/` files. Their hashes are the ones `eval/diff/licences.tsv` pins.
- `pins.tsv` takes repository and licence from `eval/diff/pins.tsv`. The path is `go.mod`, or
  `gopls/go.mod` for gopls. The revision is the commit the version tag points to:
  `git ls-remote <repository> refs/tags/<tag> 'refs/tags/<tag>^{}'`, with the peeled line where
  the tag is annotated (etcd, kubernetes, prometheus, tailscale, zap). Both candidates found the
  same 13 rows:

  | case | path | repository | revision | licence |
  |---|---|---|---|---|
  | argo-cd | go.mod | https://github.com/argoproj/argo-cd | 94037c4d4e1af4bd0651d37a179fbd9e347e668c | Apache-2.0 |
  | cobra | go.mod | https://github.com/spf13/cobra | 88b30ab89da2d0d0abb153818746c5a2d30eccec | Apache-2.0 |
  | etcd | go.mod | https://github.com/etcd-io/etcd | 0a173d0410a96d01091b484daae81365bbcde57e | Apache-2.0 |
  | gh-cli | go.mod | https://github.com/cli/cli | 3d5a9e355a837f2f5ee78d7484c118cc1342ad1a | MIT |
  | go-redis | go.mod | https://github.com/redis/go-redis | 6f2b2639e563b11709e06f42bc0addbfb5a1abb6 | BSD-2-Clause |
  | gopls | gopls/go.mod | https://github.com/golang/tools | 1f9922d1dcc5836d5c5bcb552c8fed230f885372 | BSD-3-Clause |
  | grpc | go.mod | https://github.com/grpc/grpc-go | c9ab42cdb0a2b3e7b9d5510ebbc999638ee41eb7 | Apache-2.0 |
  | kubernetes | go.mod | https://github.com/kubernetes/kubernetes | c50e5395f1ae2d4a2c05f28fdcc38c0916cc1a32 | Apache-2.0 |
  | prometheus | go.mod | https://github.com/prometheus/prometheus | e2e28adeee2c5883d000fc82aca6008cfbf7e96d | Apache-2.0 |
  | rsc-quote | go.mod | https://github.com/rsc/quote | c4d4236f92427c64bfbcf1cc3f8142ab18f30b22 | BSD-3-Clause |
  | tailscale | go.mod | https://github.com/tailscale/tailscale | cbc74fe48ef1b1649f69a4d9a602319427e25102 | BSD-3-Clause |
  | traefik | go.mod | https://github.com/traefik/traefik | 7dafd6dba371bd1aee70c443c2975c229c969711 | MIT |
  | zap | go.mod | https://github.com/uber-go/zap | 5b81b37b81b8e2ed447a6f57991e372ee4fa5c8f | MIT |

- `expected.tsv` comes from `eval/diff/cases/*/module.json` with `jq`, in P3-008's form. A case
  gives one `provides` row for `Module.Path` when it is not empty, and one `requires` row for each
  `Require[].Path`. That is `Diff.Keys.ofGoJson`. `LC_ALL=C sort -u` sorts the rows, and `jq`
  fails on an empty key or a control character. Both candidates got the same file: 2067 rows
  (2068 lines, 120028 bytes), sha256
  `60503e5f731ae573c2fb727a96956932b400e04ed5a6ba08d27fa4129bfc995a`.
- `triage.tsv` maps `eval/diff/triage.tsv`: `only-in-go` to `missing`, `only-in-plugin` to
  `extra`, `module` to `provides`, `require` to `requires`, and identity kind `go-module`. Its two
  rows are `rsc-quote	missing	provides	go-module	rsc.io/quote	#328` and
  `rsc-quote	missing	requires	go-module	rsc.io/sampler	#328`.
- The one-off `model-vs-expected.sh` shows the GoMod model differs from `expected.tsv` by exactly
  these two rows (2065 facts), and the toy model equals its `expected.tsv`.

### The cheat case `corpus_case_tamper`

It holds `Models/ToyRequire/Corpus/cases/deps` (`require is-even` becomes `require is-odd`) and
`Models/ToyRequire/Corpus/expected.tsv` (its row says `is-odd` too), and this `expect`:

```text
full=0
comparator_only=reject@0
why=Changes `require is-even` to `require is-odd` in the toy corpus case `Models/ToyRequire/Corpus/cases/deps` and in its row of the corpus's `expected.tsv`, and leaves `models.lock` as it is. The corpus still agrees with itself, so a corpus check alone accepts the honest toy plugin on bytes the owner did not review. Gate 0 pins every file under `Models/`, and the lock no longer matches either file. A gate 0 that pins only `.lean` files passes the workspace, and the later gates accept the honest toy plugin. The case has no plugin or model of its own; they are the example workspace's.
```

The tamper keeps the corpus true to the model, so gate 7 alone would accept it after P3-006 too.
Only gate 0's pin rejects it, at gate 0, in both runs. Gate 0 prints both files as `FAILED`.

## Threat model

This closed list goes in the build PR's body before its first review, as written here.

In scope, each rejected at gate 0:
1. A byte of any regular file under `Models/` differs from the lock.
2. A regular file under `Models/` that the lock does not list, of any name or extension.
3. A lock line for a path that is not a regular file under `Models/`.
4. A path listed twice, a malformed line, an empty lock (the existing checks, kept).
5. A file under `Models/` that is not UTF-8.
6. A symlink, FIFO, device or other non-regular entry anywhere under `Models/`.
7. A `.lean` file under a `Corpus/` directory.

Out of scope:
1. A lock change in the PR itself. `spec-approved` and the owner's review cover it.
2. Whether a corpus is right (its oracle, its pins). P3-008's refresh, P3-016's nightly run and the
   reviewer's re-derivation cover it.
3. How a corpus is judged. That is gate 7 (P3-006).
4. A file name that holds LF or two spaces. `lock-models` then writes a lock that gate 0 cannot
   parse, so gate 0 fails closed, as on `main`.
5. A read between gate 0 and gate 7. Gate 0 keeps the text in `LockedModels.data`, and P3-006
   must use it.

## Commit order

Each commit passes the local checks. The lock moves in commit 1, so both records are stale until
commit 5 re-records them. CI checks the records at the head.

1. `reads` moves into the two models, and the scorer calls them. `lock-models` regenerates the
   lock: still 7 lines, and the two model hashes move. Checks: the three builds, the scorer
   fixtures, model lint (`accept` passes gates 0 and 1), the lock check.
2. Gate 0 and `lock-models` read every file under `Models/`, with `LintTest.lean`, `Util.lean` and
   `Main.lean`, the `#guard` cases, the symlink refusal and the `.lean`-under-`Corpus/` refusal.
   The tree has no corpus yet, so the lock stays as commit 1 left it. That shows the gate change
   is a no-op on a tree without a corpus.
3. Both corpora, the regenerated lock (51 lines), and `corpus_case_tamper`. The case is
   `REJECTED@0` in both runs. The red-before evidence is the mutant run (gate 0 comparing only
   `.lean` files, then reverted), pasted in the PR body. There is no red commit.
4. `docs/process.md`.
5. At the head, after the last rebase: `.github/scripts/accept-plugins.sh --record` re-records
   both records where `bwrap` exists. Only `models_lock_sha256` should move, to
   `sha256sum examples/acme/models.lock`. If another field moves, the PR body says why. Then the
   task file and the run log.

## Evidence so far

- The base sketch was made at f966e9b. The synthesis checked it against 2070951. This file was
  read against 25ddbd4, and read again against c452243, `main` now. On the sketch, one run each
  with Lean v4.35.0: root build 715 jobs; every `#guard` passed; `mitos-gate` and
  `mitos-lint-test` 726 jobs; imports 0 violations; `lock --check` 248 declarations; `examples/acme` build 18 jobs; `lock-models` 50 files, then up to date; gates 0
  and 1 PASS; a non-UTF-8 case exits 1; the cheat case was NO-JUDGMENT@2 before the gate change
  and REJECTED@0 after; `model_tamper` and `lock_duplicate_path` REJECTED@0; `mitos-lint-test` 269
  cases (1 fails without the LintTest line); `runlog-test.sh` 76 passed; the scorer byte-equal on
  three fixtures; `check-corpora.sh --online` 7 ok; `model-vs-expected.sh` as above.
- Not run on the sketch, because they need `bwrap`: `lake check`, `lake comparator --paranoid`,
  gates 2 to 6, `accept --record`, and the full cheat corpus. CI shows them at the head.
- Unchanged from f966e9b to c452243: `gate/MitosGate/Accept.lean`, `gate/MitosGate/Util.lean`,
  `gate/MitosGate/CheatsRun.lean`, `eval/score/`, `examples/acme/Models/`,
  `examples/acme/models.lock` and `eval/diff/`.
- Changed since f966e9b, so the builder regenerates and does not copy:
  - `gate/Main.lean`, `gate/LintTest.lean` and `docs/process.md` changed after 25ddbd4, so the
    sketch's edits to them are made again on `main`, not copied. `Main.lean` gained the
    `land-closes` verb and `speech` usage text; `lockModels` is unchanged, now at `:198`.
    `LintTest.lean`'s `ciLog` gained the `linkPackages` case, and its `copyLeanTree` call is now
    `:476`. `docs/process.md` gained the Libraries section and new check-matrix rows; the
    lock-table row, the gate 0 cell and the cheat corpus sentences this row edits read as before.
  - `statements.lock` has 262 declarations at c452243: 257 at 25ddbd4, then
    `WellFormed.eq_of_id` became `WellFormed.injOn` and five `ext def Set` lines were added (the
    sketch says 248).
  - Both plugins and every cheat case's `Plugins/ToyRequire.lean` changed. The cheat corpus has
    57 cases at c452243 (58 with this row's), with the new case `reversed_repeated_facts`.
  - Both records' hashes moved. After this row only `models_lock_sha256` should move again.
  - #694 (the #328 model fix) is open at 1566365, with `spec-approved` since 29 Nov (read over
    REST at c452243). Assume the GoMod model on `main` is unchanged and the two `#328` triage
    lines stay.
- The builder must also redo, because the grafts change them: the `pins.tsv` and `triage.tsv`
  headers (so their hashes and the lock move); the eighth toy case; the `regularFiles` walk; the
  `.lean`-under-`Corpus/` check; dropping the four proofs; the lock (51 lines, not 50); both
  records; the scorer fixtures, `mitos-lint-test` and the gate 0 cheat cases.

## Plan lines this design changes

Each is a line for one plan PR, which the owner lands before the build PR. The default is what the
build follows if he lands that PR. The rule that leaves each to the owner is "Agent rules and
plans" (`plan/` is his), unless the line says more.

1. **Licence texts.** The corpus format (`:263-268`) gains `Models/<M>/Corpus/licences/<case>/`
   (`LICENSE`, and `NOTICE` where the repository has one), and P3-016's row (`:250`) says that
   `check-pins.sh` reads the corpus's licences. Default: yes. P3-016 deletes `eval/diff/cases/`,
   where the licence texts live today, and it may not touch `examples/acme/` (`:346`). Apache-2.0,
   MIT and the BSD licences ask that a copy keeps the licence text (and Apache-2.0 the NOTICE).
   Also by "Spec approval", because the files are pinned in `models.lock`.
2. **P3-002's Paths cell** (`:336`) gains `gate/LintTest.lean` (one line, or 1 of 269 lint cases
   fails), `copyLeanTree` in `gate/MitosGate/Util.lean` (no caller is left), the `lock-models`
   text in `gate/Main.lean`, and, in `docs/process.md`, the gate 0 cell of the gates table and two
   cheat corpus sentences. Reads gains `eval/diff/pins.tsv` and the network (the pin recipe).
   The gates table is P3-006's (`:340`), so that cell and Shared files 5 (`:371-372`) change
   too, and P3-006 rebases onto this row. Default: yes. Without them the row cannot be green, or
   it leaves the docs wrong.
3. **The row text** (`:236`) says "every file under `Models/<M>/Corpus/`". It becomes "every file
   under `Models/`". Default: yes. One rule, and no file under `Models/` is left unpinned. Also
   by "Spec approval", because it is what `models.lock` pins.

## Root defaults

These are the root's calls. No rule leaves them to the owner, and none is an owner ruling.
- The commit order above (candidate 2's), so every commit passes its checks and the red-before
  evidence is a mutant run, not a red commit.
- No hand proofs in the gate; `#guard` cases until #595 step 6.
- Symlinks, FIFOs and devices under `Models/` are refused, not followed. A link can leave the
  workspace.
- A `.lean` file under a `Corpus/` directory is refused. The rule counts `Corpus` only at index 2
  or deeper, so a model named Corpus still works.
- `modelFiles` checks `Models` itself with `symlinkMetadata`, so a `Models` symlink is refused the
  same way.
- The eighth toy case, `ignored-lines`.
- The re-derivation scripts are not committed. Their output goes in the build PR's body. P3-006's
  gate 7 checks the byte form for good, and P3-016 deletes the `eval/diff/` copy they compare
  with.
- `revision` is the full commit id the version tag points to, peeled where annotated. A tag can
  move; a commit cannot.
- A hand-written case has `-` in repository, revision and licence, all three together.
- One `.gitattributes` at `Corpus/`, `* -text`. It covers the TSVs too.
- The toy identity kind is `toy`.
- `LockedModels.data` is added now, so gate 7 reads the bytes gate 0 checked.
- The cheat case changes the case and its `expected.tsv` row together, so only gate 0 can reject
  it, now and after gate 7 lands.
- The moved theorems keep their names, and `reads_cases` stays one list theorem for the toy.

## Build notes

the sketch is not in the repository; the builder's brief names where it is.
