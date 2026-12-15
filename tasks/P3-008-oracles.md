# tasks/P3-008-oracles.md

phase: 3
goal: `eval/oracle/refresh.sh <corpus dir>...` writes each named corpus's `expected.tsv` from the real tool for its model (go/parser for GoImport and GoEnv, PyYAML for GhaUses), in one byte form, needs no network, and refuses a case the tool rejects and then writes nothing. `refresh.sh --check` writes nothing, prints a unified diff of what would change and exits 1 when a corpus differs; with no corpus named it covers every `examples/acme/Models/*/Corpus`.
statement: none (tooling task). No Lean. `go test` and `eval/oracle/test.sh` pin the behaviour.
touches: eval/oracle/ (new), this file, ops/runs/<UTC date>/P3-008-builder-<attempt>.json
must_not_touch: eval/diff/, examples/acme/, .github/, gate/, core/, eval/cheats/, eval/score/, statements.lock, models.lock, plan/, docs/, .claude/, CLAUDE.md, the root lean-toolchain and lakefile.toml
checks: `eval/oracle/test.sh` with shellcheck on PATH; `gofmt -l eval/oracle` prints nothing; the 16 planted mutants are caught (S10); changed paths are only `touches`, so `plan/` is untouched; run-log check; `.claude/scripts/plan-tasks.test.sh`; `gate` green in CI
budget: 8 iterations · 2h wall · 0.8M tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context
- Plan row P3-008 in `plan/phase-3.md` (wave W1, class A, an agent merges it), issue #669. This PR
  leaves `plan/` alone: the row's Issue link lands separately (see #698). Owns
  `eval/oracle/` (new). Reads `eval/diff/Diff/Go.lean` and `.github/scripts/install-go.sh`. Must
  not touch `eval/diff/` or `examples/acme/`. P3-010, P3-011, P3-012 and P3-016 build on it. P3-002
  runs beside it and writes the first two corpora.
- The corpus format is the plan's ("The corpus format"). The output contract below adds the byte
  form of `expected.tsv`, which the plan does not state. P3-002, P3-006 and P3-010 to P3-012 cite
  it.
- No CI job runs `eval/oracle/` until P3-016. Nothing under `.github/` changes here.
- The design came from two independent candidates and a blind judge. The files under `modules`
  were built from the picked candidate's checked sketch, with the changes the arena's synthesis
  made to it (no `gomod` oracle, no temporary file, a repeated-key refusal, `--check`, the escape
  rule, `go env` run from `/`, more fixtures, the mutants in the suite, tool versions in the
  summary line).

## Design
depth: build. The files under `modules` build with Go 1.24.7. `go vet` is clean, `gofmt -l` lists
nothing, and `eval/oracle/test.sh` passes: 5 Go tests and 32 subtests, 9 shell checks and 16 of 16
planted mutants caught. Fixtures F1 to F3 and R1 to R15. The follow-ups of #697 make it 6 Go
tests, 43 subtests, 25 mutants, F2 13 cases and R1 to R19.

revisit_when: none. It waits for no row. P3-002 writes the GoMod and ToyRequire corpora in
parallel, and `eval/oracle` does not refresh either of them (`notRefreshed`).

modules: one topic per file. Line counts are those of the build; the budget was the design's.
- `eval/oracle/go.mod`: the module `github.com/kitimark/mitos/eval/oracle`, `go 1.24`, no
  requirements, so no `go.sum` and no download. 3 lines. It is the first Go module that the
  repository builds (the `go.mod` files under `eval/fixtures/` are fixture data). Its analogue is
  `eval/diff/lakefile.toml`.
- `eval/oracle/.gitignore`: `/oracle`, the binary that `go build` in this directory leaves. 1 line.
- `eval/oracle/refresh.sh`: the command. It checks the Go release (`go env GOVERSION` from `/`),
  expands a bare `--check` to every corpus, builds the binary in a temporary directory and runs it.
  21 lines. It copies the style of `eval/diff/check-pins.sh` (exit 2, `refresh.sh:` messages).
- `eval/oracle/refresh.go`: refreshing a corpus. It holds the CLI, the model table, the corpus
  checks, the write in place and the `--check` diff. 206 lines (budget 160: `--check`, the tool in
  the summary line and the diff added 46, in the one topic "refreshing a corpus"; the diff of two
  byte strings is the first thing to move out if the file grows again). It copies the layout of
  `eval/diff/Main.lean` (usage, run, exit codes).
- `eval/oracle/expected.go`: the `expected.tsv` format: `FactKind`, `Fact`, the header, the key
  rule and `render`. 64 lines. It copies `eval/diff/Diff/Triage.lean`, a file that owns one TSV.
- `eval/oracle/gosource.go`: reading a case as Go source. It holds the one parse that both Go
  oracles use, the refusal of a file that go/parser rejects, and the Go oracles' tool version.
  26 lines.
- `eval/oracle/goimport.go`: the GoImport oracle. 19 lines.
- `eval/oracle/goenv.go`: the GoEnv oracle. 74 lines.
- `eval/oracle/ghauses.go`: runs the embedded `ghauses.py` under `python3 -I` and reads its JSON
  lines, and asks it for its versions. 54 lines.
- `eval/oracle/ghauses.py`: the GhaUses oracle. 77 lines. It copies `gate/workflow_leaves.py`
  (PyYAML, every scalar a string, `python3 -I`).
- `eval/oracle/refresh_test.go`: the fixtures and the corpus checks, run through `refresh`. 246
  lines.
- `eval/oracle/test.sh`: the whole check: `go vet`, `go test`, shellcheck, the golden form,
  `refresh.sh` end to end (plain, `--check`, no argument, the wrong Go, the Go asked from `/`, the
  wrong PyYAML, a fixture directory), and the mutants. 128 lines. It copies the fake `go` on `PATH`
  of `eval/diff/selftest.sh`.
- `eval/oracle/mutants.py`: 16 planted mutants, each one change to one rule, and the run of
  `go test` on each. It exits 1 when one is not caught. 44 lines.
- `eval/oracle/testdata/`: the fixtures. `testdata/<M>/{pins.tsv,cases/,want.tsv}` for each model,
  `testdata/refuse/<M>/<case>`, and `testdata/.gitattributes` (`* -text`). A fixture directory is
  not named `Corpus` and its golden is not named `expected.tsv`, so `refresh.sh` refuses to
  overwrite a golden with the output of the tool it tests (S8). 56 files.

types:
- `type FactKind string`, with `Provides` and `Requires`. `parseFactKind` is used only at the
  Python boundary.
- `type Fact struct { Kind FactKind; Key string }` is what an oracle reads from one case.
- `type oracle struct { read func(file string) ([]Fact, error); tool func() (string, error); identity string }`.
  `tool` names the versions the oracle ran with, for the summary line.
- `var oracles = map[string]oracle{"GoImport": {goImport, goTool, "go-module"}, "GoEnv": {goEnv,
  goTool, "env"}, "GhaUses": {ghaUses, ghaUsesTool, "gha-uses"}}`. This is the one list of models
  and their identity kinds.
- `var notRefreshed = map[string]string{"GoMod": "eval/diff --refresh writes it", "ToyRequire":
  "its expected.tsv is written by hand"}`.
- `func refresh(dir string, check bool) (out string, differs bool, err error)` refreshes or checks
  one corpus. It returns the stdout text (the summary line, and the unified diff when it differs),
  or every refusal joined.
- `func modelOf(dir string) (string, error)`, `func readCases(dir string) ([]string, error)`.
- `func checkKeys([]Fact) error`, `func render(identity string, facts map[string][]Fact) []byte`.
- `func parseGo(file string) (*ast.File, error)`.
- `func goImport(file string) ([]Fact, error)`, `func goEnv(...)` and `func ghaUses(...)` all have
  the same signature.
- In `ghauses.py`: `Loader`, PyYAML's `BaseLoader` that refuses a repeated mapping key;
  `uses_values(workflow)` yields each `uses` value; `main(argv) -> int`; the output is one JSON
  array `["requires", value]` per line, as strict UTF-8 bytes; `--version` prints Python's and
  PyYAML's versions.
- The binary's CLI, `oracle [--check] <corpus dir>...`, is internal. Only `refresh.sh` calls it,
  from a temporary directory.

statements: named behaviours, each pinned where it says.
- S1 canonical form: line 1 is the header, and the rows are distinct and in `LC_ALL=C sort -u`
  order (`TestFixtureCorpora` against `want.tsv`; `test.sh` checks every golden with `sort -c -u`).
- S2 idempotent, and nothing else is written: a second run prints `unchanged` and writes nothing,
  and after a run the corpus holds only `cases/`, `expected.tsv` and `pins.tsv`, so there is no
  temporary file for `models.lock` to pin (`TestFixtureCorpora`, `TestCheckMode`, `test.sh`).
  `expected.tsv` is written in place, and only when its bytes differ (`TestFixtureCorpora`: a hard
  link outside the corpus holds the new bytes, and an unchanged run keeps the modification time).
- S3 all or nothing: any refused case leaves `expected.tsv` byte for byte as it was, and the error
  names `<M>/<case>` and says `expected.tsv not written`; every case is read before any write
  (`TestRefusedCaseWritesNothing`, R1 to R19).
- S4 case set: the case column of `pins.tsv` equals the regular non-dot files of `cases/`. There is
  at least one case, none is listed twice, and each name matches `[A-Za-z0-9_-][A-Za-z0-9._-]*`
  (`TestCorpusShape`). The corpus directory and `cases/` are directories, and `pins.tsv`,
  `expected.tsv` when it exists and each case are regular files, not symbolic links; anything else
  is refused in either mode before any read or write (`TestCorpusShape`).
- S5 pinned tools: another Go is refused before the build, with `go env GOVERSION` asked from `/`
  so a `go.mod` in the caller's directory cannot change the answer (`test.sh`, a fake `go1.99.0`
  and a fake `go` that answers wrongly outside `/`), and another PyYAML is refused on every GhaUses
  case (`test.sh`, a fake `yaml` 5.4.1).
- S6 key rule: a key is non-empty, valid UTF-8, and has no character U+0000 to U+001F or U+007F
  (R2 to R4, R10, R11, R13, R16).
- S7 truth: each oracle gives the rows of its fixture corpus F1 to F3.
- S8 no self-written golden: `refresh.sh testdata/GhaUses` exits 2 and writes nothing (`test.sh`).
- S9 check mode: `--check` writes nothing (not even a temporary file in the corpus), prints a
  unified diff and exits 1 when a corpus differs, exits 0 when none does, and exits 2 on a refusal.
  With no corpus named it covers every `examples/acme/Models/*/Corpus`, and exits 2 when there is
  none. A run without `--check` that names no corpus exits 2 with the usage and writes nothing,
  also in a tree that holds corpora. Every argument after an optional leading `--check` is a
  corpus, and one that starts with `-` is refused before any corpus is read (`TestCheckMode`,
  `TestParseArgs`, `test.sh`).
- S10 the tests bite: 25 planted mutants each make `go test` fail (`mutants.py`, run by
  `test.sh`). They cover the Go and Python rules; S5 and S8 live in `refresh.sh` and `test.sh`,
  so no planted mutant covers them.
- S11 the summary line names the tools: `<M>: <n> cases, <r> rows, <state> (<tool>)`, with `<state>`
  `written`, `unchanged` or `differs` and `<tool>` `go1.24.7` or `python 3.13.18, PyYAML 6.0.1`
  (`TestSummaryNamesTheTools`). No version goes into `expected.tsv`.

reuse: `eval/diff/Diff/Go.lean` (the `go env GOVERSION` check run from `/`, as its `runGo` does),
`eval/diff/.go-version` with `.github/scripts/install-go.sh` (the one Go pin),
`gate/workflow_leaves.py` (PyYAML with scalars as strings, `python3 -I`), `eval/diff/selftest.sh`
(a fake tool on `PATH`), `eval/diff/check-pins.sh` (exit codes, a message per problem).

fixtures: every case is hand-written. None is copied from another project, so none needs a licence
file.
- F1 `testdata/GoImport/`: `plain`, `alias` (`_`, `.`, a name), `escape` (`\x66mt`, `net/\u0068ttp`, an
  octal `\151` and a raw string), `cgo` (`import "C"`, and a preamble that says `import
  "notreal"`), `buildtag` (`//go:build ignore` still imports), `comments` (an import in comments
  and strings is not one), `duplicate` (one row), `bom` (a leading UTF-8 BOM), `none` (no row at
  all), `unicode` (`example.com/café`), `crlf` (CRLF line ends). 11 cases, 19 rows.
- F2 `testdata/GoEnv/`: `plain` (`Getenv`, `LookupEnv`), `alias` (`import sys "os"`), `dot`
  (`import . "os"`), `shadow` (a parameter and a local named `os` do not count, and the import
  does), `nonliteral` (a variable, a constant, `"A" + "B"` and a call give no row), `paren`
  (`(("X"))` and `(os.Getenv)("Y")`), `escape` (hex and octal escapes), `notos` (another package
  imported as `os`, and `syscall.Getenv`), `blank` (`import _ "os"`, and a field named `os`),
  `setenv` (`Setenv`, `Unsetenv` and `ExpandEnv` give no row), `duplicate`, `crlf`, `dotshadow` (a
  local `Getenv` under `import . "os"` gives no row, and `LookupEnv` does). 13 cases, 14
  rows.
- F3 `testdata/GhaUses/`: `steps`, `reusable` (`jobs.<id>.uses`), `quoted` (double and single
  quotes, `docker://`, `./`), `anchor` (an alias is read), `flow`, `block-scalar`, `not-uses`
  (`uses` under `env:`, `with:`, in a comment and in `run:` text do not count), `merge-key` (`<<`
  is not applied), `duplicate`, `crlf` (CRLF line ends, plain and folded values), `expression` (a
  `uses:` value that holds `${{ }}` is the row, as YAML reads it, and `${{ }}` under `run:` gives
  none). 11 cases, 20 rows.
- R1 to R15 `testdata/refuse/<M>/`: GoImport R1 `syntax`, R2 `tab-key`, R3 `not-utf8-key`, R4
  `empty-key`; GoEnv R5 `syntax`; GhaUses R6 `two-docs`, R7 `jobs-list`, R8 `no-jobs`, R9
  `uses-mapping`, R10 `surrogate`, R11 `newline-key`, R12 `bad-yaml`, R13 `empty-uses`, R14
  `not-utf8`, R15 `repeated-key` (`uses` twice in one step); from #697, GoImport R16 `del-key`
  (`import "a\x7fb"`), GhaUses R17 `repeated-jobs`, R18 `repeated-job` (a job id twice), R19
  `repeated-steps`. Each is added to a copy of its model's
  fixture corpus, beside the good cases, so each also tests all or nothing.

cut_line: ships `eval/oracle/` with three oracles (GoImport, GoEnv, GhaUses), `refresh.sh` with
`--check`, the tests, the mutants and the fixtures. It leaves the nightly job and a CI run of
`test.sh` to P3-016, the corpora to P3-002 and P3-010 to P3-012, and gate 7's reading of
`expected.tsv` to P3-006. GoMod's `expected.tsv` stays with `eval/diff --refresh` (the plan keeps
that adapter in P3-016), so `eval/oracle/` has no `go.mod`-reading oracle and no `go mod edit`
call.

deferrals:
- To P3-016: the nightly runs `eval/oracle/refresh.sh --check` with no corpus named, after
  `.github/scripts/install-go.sh` and, for PyYAML 6.0.1, `python3 -I -c 'import yaml'` with an apt
  install of `python3-yaml`, as `ci.yml` did until #899 removed that step (today's `diff` job
  installs Go only). It also runs `eval/oracle/test.sh` (no CI job does until then). An exit of 1
  is drift, 2 is a refusal or a missing tool. The nightly's installed Go and PyYAML are the pins;
  a drift shows in the summary line of the night it first changes something.
- To P3-002: write the GoMod and ToyRequire `expected.tsv` in the byte form of the output
  contract, and keep GoMod's with `eval/diff --refresh` (GoMod is in `notRefreshed`). The case-name
  rule of gate 0 should accept what S4 accepts, or be narrower.
- To P3-006: gate 7 parses the spellings `provides` and `requires` and refuses any other. It skips
  the `#` header. It is advised to refuse an `expected.tsv` that is not in the form of the output
  contract, so that a hand-written file (ToyRequire) cannot drift from the form. P3-002 and P3-006
  use the byte form of the contract and nothing else of `eval/oracle/`. That is P3-006's call.
- To P3-010 to P3-012: each corpus's `expected.tsv` comes only from `refresh.sh`, and each PR names
  in its body the `eval/oracle` commit it refreshed with. The identity kinds are those of the table
  (O3). A key that the tool decodes from an escape is never a model fix: it is a `missing` triage
  line with an issue (the output contract, "Escapes"). A change to an oracle's truth is a new PR on
  `eval/oracle/`, not an edit in the model row.
- To a follow-up issue (O4): nothing checks that a corpus case equals the blob at its pinned
  repository and revision, or that its licence was reviewed. `check-pins.sh` covers only eval/diff's
  go.mod files.
- Not built, no row: positions or spans in the oracle output, and a one-file print mode.
  `refresh.sh` on a scratch corpus serves both needs.

owner_decisions:
- Settled by the plan (#616): the row's scope (`eval/oracle/`, go/parser, go/ast, PyYAML,
  `refresh.sh`); class A; the corpus format's columns; gate 7 runs offline on vendored truth that
  `models.lock` pins; corpora are vendored and repositories are fetched (question 9).
- The root's defaults, not owner rulings. An owner answer replaces a default:
  - O1. Does a `gomod` oracle move into `eval/oracle/`, so one command refreshes every corpus?
    Default: no, the plan stands (P3-016 keeps `eval/diff`'s Go adapter and `--refresh`). An answer
    of "yes" adds `gomod.go`, a GoMod fixture corpus and a GoMod refusal, changes the P3-008 and
    P3-016 Task cells, and moves GoMod out of `notRefreshed`.
  - O2. Is the byte form of `expected.tsv` in this file (header line, LF, distinct rows in
    `LC_ALL=C sort -u` order) the form for every corpus? Default: yes, and the briefs of P3-002 and
    P3-006 cite it.
  - O3. Identity kinds `env` for GoEnv (as `core/Mitos/Core/Spec/Chains.lean` spells it) and
    `gha-uses` for GhaUses, and the GhaUses key is the whole `uses:` value with its `@ref`?
    Default: yes. P3-011 and P3-012 lock them under `spec-approved`.
  - O4. Who checks corpus cases against their pinned blobs and licences? Default: a follow-up issue
    for P3-016.
  - O5. Does CI run `eval/oracle/test.sh` before P3-016 (for example in P3-001's early `.github`
    PR)? Default: no, the plan stands; until then each PR that edits `eval/oracle/` or a corpus
    carries the test output, and its verifier re-runs it.
  - O6. `eval/oracle/` is agent-merged, and it decides what a new corpus's `expected.tsv` says. An
    existing pinned corpus cannot move without `spec-approved`. Default: it stays agent-merged, and
    each model PR names the `eval/oracle` commit it refreshed with.

library: none. This row writes no Lean: `eval/oracle/` is Go, Python and shell, and it proves
nothing. The Mathlib sites of the pilot belong to the model and author rows.

## The output contract

This is what P3-002, P3-006, P3-010 to P3-012 and P3-016 rely on. It is stated once, here.
`refresh.go`, `expected.go` and the oracle files implement it, and the fixtures pin each line.

**The command.**

```text
eval/oracle/refresh.sh [--check] <corpus dir>...
eval/oracle/refresh.sh --check
```

- `<corpus dir>` is `.../Models/<M>/Corpus`. `<M>` picks the oracle. A run without `--check` names
  at least one corpus, so a builder cannot rewrite another row's corpus by accident.
- `--check` alone covers every `examples/acme/Models/*/Corpus`. `--check` writes nothing: it
  prints a unified diff of what would change.
- It needs Go at the release in `eval/diff/.go-version` (1.24.7) on `PATH`. For a GhaUses corpus,
  it also needs `python3` with PyYAML 6.0.1. It uses no network.
- It prints one line per corpus on stdout: `<M>: <n> cases, <r> rows, <state> (<tool>)`, with
  `<state>` `written`, `unchanged` or, under `--check`, `differs` (then the diff follows), and
  `<tool>` `go1.24.7` or `python 3.13.18, PyYAML 6.0.1`. A corpus that is not refreshed prints
  `<M>: not refreshed, <reason>`. Each refused case goes on stderr, as `<M>/<case>: <reason>`.
- Exit 0: every named corpus was written, unchanged, or not refreshed by design. Exit 1: `--check`
  found a corpus that differs, and no corpus was refused. Exit 2: anything else, a refusal first.
  A corpus with a refused case keeps its old `expected.tsv` byte for byte. Each corpus is all or
  nothing on its own, so the other named corpora are still refreshed.

**The file.** `Models/<M>/Corpus/expected.tsv`, as `refresh.sh` writes it:

1. UTF-8 with no BOM, LF line ends, and an LF after the last line.
2. Line 1 is exactly `# case<TAB>fact kind<TAB>identity kind<TAB>key`.
3. Every other line is one row of 4 TAB-separated fields: case, fact kind, identity kind, key.
4. The rows are distinct and sorted by their bytes, as `LC_ALL=C sort -u` sorts them. A hand-written
   file passes `tail -n +2 expected.tsv | LC_ALL=C sort -c -u`.
5. A row means that the real tool, at the pinned release, reads this fact kind, identity kind and
   key from that case's bytes at least once. Count, order and position are not recorded.
6. A case with no fact has no row. Every row's case is a case of `pins.tsv`.

**The fields.**

- case: a name from the first column of `pins.tsv`, matching `[A-Za-z0-9_-][A-Za-z0-9._-]*`. It is
  also the name of the file `cases/<case>`.
- fact kind: `provides` or `requires`, the names of `Mitos.FactKind`'s constructors. The oracles
  never write `binds`. GoImport, GoEnv and GhaUses write `requires` only.
- identity kind, one per model: GoMod `go-module` (written by `eval/diff --refresh`, not by this
  tool), GoImport `go-module`, GoEnv `env`, GhaUses `gha-uses`.
- key: the value that the tool reads, after unquoting and unescaping. It is not the source text.
  It is non-empty, valid UTF-8, and has no character U+0000 to U+001F or U+007F. A case with a key
  that breaks this rule is refused.

Triage lines use the same spellings for the fact kind, the identity kind and the key.

**Escapes.** A fact's key in a plugin's output is the text at its span (`Mitos.Span.text`). The
oracle's key is the tool's value. When the two differ, no plugin can give the key: for `"a\x62c"`
the oracle says `abc` (and for `"h\151j"` it says `hij`, and for `"\x66mt"` it says `fmt`), and the
bytes at the span are the source text. Such a row is a model gap that gate 7 shows. It ends as a
`missing` triage line with an issue, never as a model fix, because no model can read the key from
the span. The oracle does not hide it, and the `escape` fixtures keep these cases on purpose. A raw
string, a quoted YAML value without escapes and an unquoted one are anchored, and a model can read
them.

**The truth of each oracle.**

- **GoImport** (`goimport.go`): go/parser of Go 1.24.7 parses the whole case. It gives one
  `requires` row for each import spec: the path after `strconv.Unquote` (escapes decoded, raw
  strings read). This holds whatever the import's name is (`_`, `.` or an alias), and includes
  `"C"`. Build constraints are ignored, so a `//go:build ignore` file still imports. CRLF line ends
  change nothing. A case that go/parser rejects is refused, and so is a case with invalid UTF-8,
  since the scanner rejects it. go/parser is the truth, not `go list`: go/parser accepts import
  paths that `go list` rejects, such as `"a b"`, `"a\\b"`, `"fmt "` and a path with U+0085, and
  the oracle writes a row for each.
- **GoEnv** (`goenv.go`): the same parse. It gives one `requires` row for each call, anywhere in the
  file, of package os's `Getenv` or `LookupEnv` with exactly one argument that is a string literal
  once its parentheses are removed. The key is the literal's value. The file's `import "os"` specs
  give package os's names: `os`, an alias, or a dot import (then a bare `Getenv(...)` counts).
  `_` gives none. A name that the file itself declares, such as a parameter or a local named `os`,
  shadows the import. go/parser's object resolution tells this (`ast.Ident.Obj`, named
  `declaredInFile`). In a package that compiles, this matches Go's scoping, because a name declared
  in another file of the package cannot share a name with an import. These give no row: a
  non-literal argument (a variable, a constant, a concatenation, a call), `syscall.Getenv`,
  `os.Setenv`, `os.Unsetenv`, `os.ExpandEnv`, another package imported as `os`, and a field named
  `os`.
- **GhaUses** (`ghauses.py`): PyYAML 6.0.1's pure-Python `BaseLoader` reads the case as one YAML
  document of UTF-8 text. Every scalar is a string, so `on:` stays `on`. Aliases are resolved.
  Merge keys (`<<`) are not applied. It gives one `requires` row for each `jobs.<id>.uses` and each
  `jobs.<id>.steps[n].uses`: the value as YAML reads it (quotes removed, block scalars folded, CRLF
  read as a line end). `uses` anywhere else gives no row: under `with:` or `env:`, at the top level,
  in a comment, or in `run:` text. It refuses: text that is not UTF-8, a YAML error, more than one
  document, a mapping that repeats a key (at any depth, since the loader would keep only the last
  value silently), a root that is not a mapping, a missing `jobs`, a `jobs`, job or step that is
  not a mapping, `steps` that is not a sequence, and a `uses` that is not a scalar.

**What the oracle does not evaluate.** A `uses:` value that holds a `${{ }}` expression is a row
as YAML reads it, unchanged: the oracle runs no expression, reads no matrix and resolves no input.
The same goes for a `.` path or a `docker://` reference: the key is the string.

**The corpus that refresh accepts.** The directory is `.../Models/<M>/Corpus`. Refresh checks only
the `<M>/Corpus` part: the name of the directory above `<M>` is not read. `<M>` has an oracle,
or is listed as not refreshed (GoMod, ToyRequire). `pins.tsv` lists at least one case, none twice,
in its first column, and refresh reads no other column. Lines that are empty or start with `#` are
skipped. The regular files of `cases/` whose names do not start with `.` are exactly those cases.
Refresh reads `cases/<case>` and writes only `expected.tsv`, in place and only when its bytes
differ. It creates no other file in the corpus, because `models.lock` pins every file there.

**Versions.** Go is the release in `eval/diff/.go-version` (1.24.7). `install-go.sh` pins its
archive's SHA256. `refresh.sh` checks `go env GOVERSION` with `GOTOOLCHAIN=local`, run from `/`, so
a `go.mod` in the caller's directory cannot change the answer, and go/parser is compiled in from
that release. PyYAML is 6.0.1 (`PYYAML` in `ghauses.py`), checked on every run, with the
pure-Python loader, so whether libyaml is present does not matter. Python's own version is not
pinned (3.12 on the ubuntu-24.04 runner, 3.13 where this was built; the summary line names it). There is no
network: the module has no requirements, and `GOPROXY=off`. The versions are in the summary line
and in no file: a tool bump that changes no fact changes no corpus, and so needs no
`spec-approved`.

**Determinism.** The bytes are a function of the case bytes, the Go release, the PyYAML release and
the source of `eval/oracle/`. A second run writes nothing.

## Done when
- [ ] all `checks` pass locally
- [ ] no `sorry`, no new axioms
- [ ] run-log record written (ops/runs/)
