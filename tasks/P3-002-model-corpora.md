# tasks/P3-002-model-corpora.md

phase: 3
goal: Each model says which files it reads (`reads`), and its corpus sits under `Models/<M>/Corpus/`, pinned file by file in `models.lock`, so gate 7 can judge a plugin on bytes the owner reviewed.
statement: none in statements.lock (no core change). No new gate theorem: `#guard` cases pin the lock check, and the lock-check statement is a deferral: the gate was closed to Mathlib when P3-002 shipped, and ML-C6 (#658) proved it in #909 as `MitosGate.Accept.lockCheck_eq_nil_iff`. Model theorems `Models.GoMod.reads_*` (9, moved) and `Models.ToyRequire.reads_cases` (moved), pinned through models.lock
touches: examples/acme/Models/GoMod.lean (reads and its theorems only), examples/acme/Models/ToyRequire.lean (reads and its theorem only), examples/acme/Models/GoMod/Corpus/ (new), examples/acme/Models/ToyRequire/Corpus/ (new), examples/acme/models.lock, examples/acme/accepted/GoMod.json, examples/acme/accepted/ToyRequire.json, gate/MitosGate/Accept.lean (LockedModels, regularFiles moved above modelFiles, modelFiles, isModule, corpusLeanError, fileError, entryError, lockErrors, lockCheck and their #guard cases, the lock check in provenance), gate/Main.lean (lock-models usage, lockModels output and doc text), gate/model-files-test.sh (model file and corpus integration checks), gate/LintTest.lean (the toy-workspace copy in ciLog), gate/MitosGate/Util.lean (delete copyLeanTree), eval/cheats/corpus_case_tamper/ (new), eval/cheats/corpus_lean_file/ (new), eval/score/Score.lean (imports, factsOf and its two theorems), eval/score/Score/GoMod.lean, docs/process.md (only the lock paragraph of "Lock files pin meaning" and the gate 0 cell of the gates table), tasks/P3-002-model-corpora.md, ops/runs/<UTC date>/P3-002-builder-<attempt>.json
must_not_touch: statements.lock, core/, each model's Holds and every other declaration of the model modules, examples/acme/Models/*/Examples.lean and Adequacy.lean, examples/acme/Plugins/, eval/diff/, existing cases in eval/cheats/, .github/, plan/, the rest of gate/
checks: build (root `lake build`; `lake build` in examples/acme; `lake --dir eval/score build`), imports (`lake exe mitos-gate imports`), lock (`lake exe mitos-gate lock --check`, unchanged at 262 declarations at c452243), models lock (`lake exe mitos-gate lock-models --workspace examples/acme --check`), lint-test (`lake exe mitos-lint-test`), runlog-test (`bash gate/runlog-test.sh`), accept-toy and accept-gomod at the head with `.github/scripts/accept-plugins.sh --record`, cheats (`lake exe mitos-gate cheats`, all cases in CI; locally corpus_case_tamper, model_tamper, lock_duplicate_path and the model_approved=yes cases), the pre-change gate 0 on the synthetic corpus_case_tamper fixture, scorer (`lake --dir eval/score exe mitos-score eval/fixtures/<toy|gomod|chain>`, bytes equal to main), corpus (one-off upstream byte, pinned Go oracle and Lean model comparisons, not committed), lake check and `lake comparator --paranoid` in CI, run-log check
budget: 2 iterations · 5h wall · 3M tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context
- Plan row P3-002 in `plan/phase-3.md:236`, issue #663. Class B: the owner merges it, with
  `spec-approved` (`gate/`, `eval/cheats/`, `docs/process.md`, `models.lock`). Wave W1. Its Paths
  row is `:336`. The corpus format is `:261-272`. Shared files are `:350-378`.
- P3-008 merged in #691. Its contract is `tasks/P3-008-oracles.md` on `main`. This row writes the
  GoMod and ToyRequire `expected.tsv` in that file's byte form. GoMod is in P3-008's
  `notRefreshed`: its rows come from the `module.json` files that `eval/diff --refresh` writes.
- #694 fixed the quoted module paths from #328. Both triage tables have only a header. #595 step 6 (in its comment of 2026-11-28; the body has
  4 steps) is where gate theorems with Mathlib come. Its row is ML-C6 (#658), which opens the
  gate to the libraries.
- Rows that build on this one: P3-005, P3-006, P3-007, P3-009, P3-010 to P3-012, P3-016.
- **Dropped neighbour: ML-C8d (#707).** Ruling F (`plan/phase-3.md`, rulings) dropped this row,
  so nothing here waits for it or makes room for it. It would have added `library` and `meaning`
  lines to `models.lock`. This row still keeps the hash lines as one block in `sha256sum` form, as
  on `main`. It keeps one parser, `Accept.lockEntries`, which rejects every line that is not a hash
  line (`models.lock has a malformed line: …`), and adds no second parser or lock reader. It keeps
  `lockEntries_renderLock` (the round-trip theorem on `main`) unchanged. It adds no line-kind sum
  type, since with one kind it would be speculative.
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
- `gate/Main.lean`: `lock-models` says "files", not "models". The usage text, two output strings and the existing doc text change.
- `gate/LintTest.lean`: the CI-log test copies the whole toy `Models/` tree with
  `CheatsRun.copyTree`, so gate 0 sees the corpora. 1 line (`:476` at c452243).
- `gate/MitosGate/Util.lean`: `copyLeanTree` goes; it has no caller left. −5 lines.
- `eval/score/Score.lean`, `eval/score/Score/GoMod.lean`: the scorer calls the models' `reads`.
  −25 lines net.
- `eval/cheats/corpus_case_tamper/`: the new case. Its layout copies `eval/cheats/model_tamper/`.
- `docs/process.md`: 2 places, listed in `touches`. The cheat `expect` keys' meanings live in
  `gate/MitosGate/Cheats.lean` and `CheatsRun.lean`, not in `docs/process.md`.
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
  "Models is not a directory" error. An error of the walk becomes an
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
- In `provenance`: `files ← modelFiles`; `(modules, data) := files.partition (isModule ·.1)`; the model file
  is looked up among `modules`; each path's `corpusLeanError` is an error; `actual ← files.mapM`
  (path, `sha256` of the text); `errs := errs ++ lockCheck lock actual`;
  the result carries `files := modules` and `data`.

statements:
- No hand proofs in the gate. `lockCheck` and `lockErrors` stay pure, pinned by the `#guard` cases
  below. The gate allows Batteries and Mathlib since #909, so a gate theorem that a library proves
  uses the library (ruling D) and gets no hand proof. The gate was closed to Mathlib when P3-002 shipped, and ML-C6 proved the statement in #909 (`MitosGate.Accept.lockCheck_eq_nil_iff`).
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

library: At bf4ccf8 the pins are Lean v4.36.0, Mathlib fc4f59e and Batteries b4b25a3.
- Both model modules remain package-free. The existing scorer predicates use toolchain
  `List.isSuffixOf` and Boolean equality. Their ten concrete path theorems move with their
  `decide` proofs. Scorer dispatch and its branch proofs use the model names and `simp`.
- Gate and model import policies are `Imports.Layer.gate.allowed` and
  `Imports.Layer.plugin.allowed`, respectively.
  The gate reuses its regular-file walk, `System.FilePath.symlinkMetadata`, `Array.partition`,
  `List.lookup` and `List.filterMap`. The new definitions classify file paths and build
  gate-specific diagnostics. The writer and reader share the existing lock rendering and parsing.
- `List.Duplicate` and `List.dedup` do not return the first repeated path for a diagnostic.
  The parser keeps `listedTwice_eq_none`, `lockEntries_nodup` and `lockEntries_renderLock`.
  They already use toolchain lemmas, including `List.splitOn_append_cons_self_of_not_mem`.
  The new lock cases use `#guard`. The general lock theorem belongs to #658.
- `Main.lean` changes CLI wording. `LintTest.lean` reuses `CheatsRun.copyTree`.
  `Util.lean` loses the old Lean-only copy. These files add no proof.
- Refactor first: move the path predicates out of the scorer. No library import or independent
  refactor is needed for these changes.
- Models may import any pinned library (ruling F, `docs/process.md`, Libraries), though a judged
  one that does fails gate 2 until #919 (dated note: #919 landed as P3-M1, so a judged model that
  imports a library now builds), and `gate/` may too (`Imports.libraries_everywhere`). A
  gate theorem that a
  library proves uses the library (ruling D). This row adds no proof to the gate, so it needs no
  library lemma, and the moved model theorems are `decide` proofs that use none. The lock-check
  statement is in `deferrals`.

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
  comparison with the original gate 0 and its module-only lock on the same synthetic data.
- The existing cases `model_tamper` and `lock_duplicate_path` (still reject@0), and every
  `model_approved=yes` case (25 at c452243; the re-pin covers the corpora).
- The ToyRequire corpus (8 cases) and the GoMod corpus (13 cases). The one-off checks
  `check-corpora.py --online` and `model-vs-expected.lean` compare the sources and model output.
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
- P3-009 follows the merged #694 model and the empty triage tables (plan criterion 5).
- To P3-016: `mitos-diff pins` (`eval/diff/Diff/Pins.lean`, which replaced `eval/diff/check-pins.sh`
  in #1020) reads `licences/<case>/` and `cases/<case>` from the GoMod
  corpus, and checks its `revision` and `licence` against `eval/diff/pins.tsv` and
  `licences.tsv`. The second copy of the cases goes. Until then the two copies are kept equal by
  hand (Shared files 7), and only P3-009 edits both.
- To #595 step 6, ML-C6 (#658): done in #909 as `MitosGate.Accept.lockCheck_eq_nil_iff`. It states, with Mathlib, "the lock check passes exactly when the lock is not empty, parses and lists every file under `Models/` with its hash, and nothing else"
  (`lockCheck lock actual = [] ↔ lock ≠ "" ∧ ∃ listed, lockEntries lock = .ok listed ∧ ∀ e, e ∈ actual ↔ e ∈ listed`).
- Minor follow-up: a CRLF toy case cannot be written, because the toy's keys would keep the CR,
  and P3-008's form bans control characters in keys.

owner_decisions:
- Settled by the plan (#616): corpora live under `Models/<M>/Corpus/`, and `models.lock` pins
  them; no new record field; the corpus format (`:261-272`); lint and the layout check read only
  `.lean` files; question 4 (gate 8 is his `spec-approved` on the model and corpus plus the
  verdict, yes); question 5 (`models.lock` pins the corpus and its triage, yes).
- Ruling F settles question 3: models may import any pinned library. The plan's own default
  that holds until he answers: question 9 (corpora are vendored).
- The root's defaults, not owner rulings, are in "Plan lines this design changes" and "Root
  defaults" below. An owner answer replaces a default.

## Done when
- [x] all `checks` pass locally (the full legacy cheat executions are left to CI; local coverage below)
- [x] no new `sorry` or axioms
- [x] run-log record written (ops/runs/)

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
  - a `.lean` file sits under a `Corpus/` directory inside a model directory (by its extension it would count as a module,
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

- `expected.tsv` uses the `Diff.Keys.ofGoJson` rule on the 13 vendored JSON files.
  Python emitted distinct rows in UTF-8 byte order. The check regenerated the JSON with the
  pinned Go 1.24.7 and compared all keys. The file has 2,067 rows (2,068 lines, 120,028 bytes),
  sha256 `60503e5f731ae573c2fb727a96956932b400e04ed5a6ba08d27fa4129bfc995a`.
- Since #694 every expected fact is present. The vendored and corpus triage tables contain
  only their respective headers. The quoted `rsc-quote` case contributes both facts.
- The model comparison requires all 2,067 distinct GoMod rows and all eight ToyRequire rows.

### The cheat case `corpus_case_tamper`

The case changes `require is-even` to `require is-odd` in both the toy input and its expected
row, and uses the example plugin. Its [expect file](../eval/cheats/corpus_case_tamper/expect)
requires gate 0 rejection in both modes.

The tamper keeps the corpus true to the model, so gate 7 alone would accept it after P3-006 too.
Only gate 0's pin rejects it, at gate 0, in both runs. Gate 0 prints both files as `FAILED`.

## Threat model

threat_model: The closed lists below apply to a stable workspace tree while gate 0 reads it.

In scope, each rejected at gate 0:
1. A byte of any regular file under `Models/` differs from the lock.
2. A regular file under `Models/` that the lock does not list, of any name or extension.
3. A lock line for a path that is not a regular file under `Models/`.
4. A path listed twice, a malformed line, an empty lock (the existing checks, kept).
5. A file under `Models/` that is not UTF-8.
6. A symlink, FIFO, device or other non-regular entry anywhere under `Models/`, or a
   non-directory at `Models` itself.
7. A `.lean` file below a directory component named `Corpus` inside a model directory.
   `Models/Corpus/Examples.lean` is a module of the model named Corpus.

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

The records first change in commit 5. The local verification and CI record checks apply to the combined change.

1. `reads` moves into the two models, and the scorer calls them. `lock-models` regenerates the
   lock: still 7 lines, and the two model hashes move. Checks: the three builds, the scorer
   fixtures, model lint (`accept` passes gates 0 and 1), the lock check.
2. Gate 0 and `lock-models` read every file under `Models/`, with `LintTest.lean`, `Util.lean` and
   `Main.lean`, the `#guard` cases, the symlink refusal and the `.lean`-under-`Corpus/` refusal.
   The tree has no corpus yet, so the lock stays as commit 1 left it. That shows the gate change
   is a no-op on a tree without a corpus.
3. Both corpora, the regenerated lock (51 lines), and `corpus_case_tamper`. The case is
   `REJECTED@0` in both runs. The control runs the base gate 0 on the same synthetic data and the seven-file lock.
4. `docs/process.md`.
5. At the head, after the last rebase: `.github/scripts/accept-plugins.sh --record` re-records
   both records where `bwrap` exists. Only `models_lock_sha256` should move, to
   `sha256sum examples/acme/models.lock`. If another field moves, the PR body says why. Then the
   task file and the run log.

## Evidence so far

- The base sketch was made at f966e9b. The synthesis checked it against 2070951. This file was
  read against 25ddbd4, then against c452243 before implementation. On the sketch, one run each
  with Lean v4.35.0: root build 715 jobs; every `#guard` passed; `mitos-gate` and
  `mitos-lint-test` 726 jobs; imports 0 violations; `lock --check` 248 declarations; `examples/acme` build 18 jobs; `lock-models` 50 files, then up to date; gates 0
  and 1 PASS; a non-UTF-8 case exits 1; the cheat case was NO-JUDGMENT@2 before the gate change
  and REJECTED@0 after; `model_tamper` and `lock_duplicate_path` REJECTED@0; `mitos-lint-test` 269
  cases (1 fails without the LintTest line); `runlog-test.sh` 76 passed; the scorer byte-equal on
  three fixtures; the sketch's one-off corpus checks 7 ok and the model comparison as above. The
  builder's versions of these checks are `check-corpora.py --online` and `model-vs-expected.lean`
  (Design, above).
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
    `:476`. `docs/process.md` was cut to rules only; this row edits only its lock paragraph of
    "Lock files pin meaning" and the gate 0 cell, and the cheat `expect` keys' meanings live in
    `gate/MitosGate/Cheats.lean` and `CheatsRun.lean`.
  - `statements.lock` has 262 declarations at c452243: 257 at 25ddbd4, then
    `WellFormed.eq_of_id` became `WellFormed.injOn` and five `ext def Set` lines were added (the
    sketch says 248).
  - Both plugins and every cheat case's `Plugins/ToyRequire.lean` changed. The cheat corpus has
    57 cases at c452243, including `reversed_repeated_facts`. The build adds two, for 59.
  - Both records' hashes moved. After this row only `models_lock_sha256` should move again.
  - After this sketch, #694 merged and removed both #328 triage rows. The build uses that model.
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
   text in `gate/Main.lean`, and, in `docs/process.md`, the gate 0 cell of the gates table (the
   cheat `expect` keys' meanings live in `gate/MitosGate/Cheats.lean` and `CheatsRun.lean`). Reads gains `eval/diff/pins.tsv` and the network (the pin recipe).
   The gates table is P3-006's (`:340`), so that cell and Shared files 5 (`:371-372`) change
   too, and P3-006 rebases onto this row. Default: yes. Without them the row cannot be green, or
   it leaves the docs wrong.
3. **The row text** (`:236`) says "every file under `Models/<M>/Corpus/`". It becomes "every file
   under `Models/`". Default: yes. One rule, and no file under `Models/` is left unpinned. Also
   by "Spec approval", because it is what `models.lock` pins.

## Root defaults

These are the root's calls. No rule leaves them to the owner, and none is an owner ruling.
- Candidate 2 supplied the commit order. The build checks the final tree and compares the
  base and current gate 0 on a benign corpus mismatch.
- No hand proofs in the gate; `#guard` cases pin the lock check, and the gate was closed to Mathlib when P3-002 shipped (ML-C6 proved the statement in #909).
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

The build follows the merged Phase 3 plan at bf4ccf8. The owner handoff adds two regression
pins to the original paths: `corpus_lean_file` exercises a re-pinned, harmless Lean example at
gate 0, and `gate/model-files-test.sh` exercises file handling through the actual acceptance gate.
The flip for `corpus_lean_file` (docs/process.md, Security fixes) comes from the independent
verifier on #797 at 72fce59: with `corpusLeanError` dropped from `provenance`, the case is
ACCEPTED in both modes, and the head rejects it at gate 0 (#810).
P3-006 has a plan row and issue #667 but no task file at this base. Its worker and Gate 7 stay
with their respective rows.

The resulting lock has 51 lines, including every one of the 44 corpus files. Its SHA-256 is
`f98d67d8a29ae4d5296fcaffbf447995e18658c4564f3008bca4753ccf3f8605`. Both paranoid
acceptance runs wrote new records. Only `models_lock_sha256` changed. All three scorer
fixtures matched the base byte for byte. Both actual model outputs matched the expected TSVs.
The Go oracle and exact upstream bytes were checked independently at all 13 revisions.
The benign mismatch control uses the original gate 0 on the seven-file lock. The new gate
reports both changed files. The two new fixtures and two existing lock fixtures each reject
at gate 0 in both modes. The 26 approved-model overlays were separately re-pinned and
verified as data. CI exercises the full cheat suite.

The baseline gate 0 reported `PASS` for the paired synthetic mismatch. On the reviewed change,
imports reported zero violations and the core lock matched all 262 declarations. All 269 lint
cases and 76 run-log tests passed. The core kernel check and paranoid comparator passed.
The repository record-replay script reproduced both committed JSON files byte for byte.
Local review added a direct empty-lock assertion and corrected the documentation.
