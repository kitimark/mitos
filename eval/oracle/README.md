# eval/oracle: the expected observations of a model corpus

`refresh.sh` writes a corpus's `expected.tsv` from the real tool for its model. Gate 7 compares a
plugin's observations with that file. This is the contract `refresh.go`, `expected.go` and the oracle files
implement. `test.sh` and `go test` pin each line, and `mutants.py` checks that the tests catch a
broken rule.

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
  it also needs Lean and a current `lake build L4YAML.Parser.Composition`, which `lake build`
  includes. It uses no network.
- It prints one line per corpus on stdout: `<M>: <n> cases, <r> rows, <state> (<tool>)`, with
  `<state>` `written`, `unchanged` or, under `--check`, `differs` (then the diff follows), and
  `<tool>` `go1.24.7` or `lean 4.37.1, L4YAML 37d8025e`. A corpus that is not refreshed prints
  `<M>: not refreshed, <reason>`. Each refused case goes on stderr, as `<M>/<case>: <reason>`.
- Exit 0: every named corpus was written, unchanged, or not refreshed by design. Exit 1: `--check`
  found a corpus that differs, and no corpus was refused. Exit 2: anything else, a refusal first.
  A corpus with a refused case keeps its old `expected.tsv` byte for byte. Each corpus is all or
  nothing on its own, so the other named corpora are still refreshed.

**The file.** `Models/<M>/Corpus/expected.tsv`, as `refresh.sh` writes it:

1. UTF-8 with no BOM, LF line ends, and an LF after the last line.
2. Line 1 is exactly `# case<TAB>type<TAB>field=text...`.
3. Every other line is one row of TAB-separated cells: the case, the type of the observation, then
   one cell `<name>=<text>` for each of its fields, in the order in which the model declares them.
   A name ends at the first `=`, so a text may hold more of them.
4. The rows are distinct and sorted by their bytes, as `LC_ALL=C sort -u` sorts them. A hand-written
   file passes `tail -n +2 expected.tsv | LC_ALL=C sort -c -u`.
5. A row means that the real tool, at the pinned release, reads this observation, with these texts
   together, from that case's bytes at least once. Count, order and position are not recorded, and
   neither are the key and the scope, which follow from the type.
6. A case with no observation has no row. Every row's case is a case of `pins.tsv`.

**The fields.**

- case: a name from the first column of `pins.tsv`, matching `[A-Za-z0-9_-][A-Za-z0-9._-]*`. It is
  also the name of the file `cases/<case>`.
- type and fields, as each model declares them:

  | Model | Type | Fields |
  |---|---|---|
  | GoMod (written by `eval/diff --refresh`, not by this tool) | `go.module` | `module` |
  | | `go.requirement` | `module`, `version` |
  | | `go.replace` | `module`, `target` |
  | GoImport | `go.import` | `alias` when the import has a name, `package` |
  | GoEnv | `go.env-read` | `key` |
  | GhaUses | `gha.uses` | `value` |

- text: the value that the tool reads, after unquoting and unescaping. It is not the source text.
  It is non-empty, valid UTF-8, and has no character U+0000 to U+001F or U+007F. A case with a text
  that breaks this rule is refused.

A triage line is `case<TAB>missing|extra<TAB>issue<TAB>type<TAB>field=text...`, with the same
spellings.

**Escapes.** A field's text in a plugin's output is the text at its span (`Mitos.Span.text`). The
oracle's text is the tool's value. When the two differ, no plugin can give it: for `"a\x62c"`
the oracle says `abc` (and for `"h\151j"` it says `hij`, and for `"\x66mt"` it says `fmt`), and the
bytes at the span are the source text. Such a row is a model gap that gate 7 shows. It ends as a
`missing` triage line with an issue, never as a model fix, because no model can read the value from
the span. The oracle does not hide it, and the `escape` fixtures keep these cases on purpose. A raw
string, a quoted YAML value without escapes and an unquoted one are anchored, and a model can read
them.

**The truth of each oracle.**

- **GoImport** (`goimport.go`): go/parser of Go 1.24.7 parses the whole case. It gives one
  `go.import` row for each import spec: `package` is the path after `strconv.Unquote` (escapes
  decoded, raw strings read), and `alias` is the import's name when it has one (`_` and `.`
  included). `"C"` counts too. Build constraints are ignored, so a `//go:build ignore` file still imports. CRLF line ends
  change nothing. A case that go/parser rejects is refused, and so is a case with invalid UTF-8,
  since the scanner rejects it. go/parser is the truth, not `go list`: go/parser accepts import
  paths that `go list` rejects, such as `"a b"`, `"a\\b"`, `"fmt "` and a path with U+0085, and
  the oracle writes a row for each.
- **GoEnv** (`goenv.go`): the same parse. It gives one `go.env-read` row for each call, anywhere in the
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
- **GhaUses** (`ghauses.lean`): the L4YAML of `gate/vendor/l4yaml` reads the case as one YAML
  document of UTF-8 text. Every scalar is a string, so `on:` stays `on`. An alias gives the nearest
  earlier node with its anchor. Merge keys (`<<`) are not applied. It gives one `gha.uses` row for
  each `jobs.<id>.uses` and each `jobs.<id>.steps[n].uses`: the value as YAML reads it (quotes
  removed, block scalars folded, CRLF read as a line end). `uses` anywhere else gives no row: under
  `with:` or `env:`, at the top level, in a comment, or in `run:` text. `mem_usesValues` proves this
  about the parsed document. It refuses: text that is not UTF-8, a YAML error, no document or more
  than one, a mapping at any depth that repeats a key or has a key that is not a scalar, an alias
  inside its own anchor, a root that is not a mapping, a missing `jobs`, a `jobs`, job or step that
  is not a mapping, `steps` that is not a sequence, and a `uses` that is not a scalar.

  Two limits, both the owner's decision:
  - **No check from outside Lean.** The gate's workflow reader uses the same parser, and the GhaUses
    model is Lean too. A parser bug shows here only where the model, which reads lines and does not
    use L4YAML, differs.
  - **A hidden `uses:`.** After U+2028 or U+0085 in a comment, L4YAML and the model read the rest of
    the line as comment. YamlDotNet 5.3.0, which the source of GitHub's runner references, starts a
    new line there and reads a `uses:` on it. The `unicode-break` fixture pins that no row is written.

**What the oracle does not evaluate.** A `uses:` value that holds a `${{ }}` expression is a row
as YAML reads it, unchanged: the oracle runs no expression, reads no matrix and resolves no input.
The same goes for a `.` path or a `docker://` reference: the key is the string.

**The corpus that refresh accepts.** The directory is `.../Models/<M>/Corpus`. Refresh checks only
the `<M>/Corpus` part: the name of the directory above `<M>` is not read. `<M>` has an oracle,
or is listed as not refreshed (GoMod, ToyRequire). `pins.tsv` lists at least one case, none twice,
in its first column, and refresh reads no other column. Lines that are empty or start with `#` are
skipped. The regular files of `cases/` whose names do not start with `.` are exactly those cases.
Refresh reads `cases/<case>` and writes only `expected.tsv`, in place and only when its bytes
differ. It does not read the hand-written `paths.tsv`. It creates no other file in the corpus, because gate 7 refuses a file outside the layout.

**Versions.** Go is the release in `eval/diff/.go-version` (1.24.7). `.github/scripts/install-go.sh` pins its
archive's SHA256. `refresh.sh` checks `go env GOVERSION` with `GOTOOLCHAIN=local`, run from `/`, so
a `go.mod` in the caller's directory cannot change the answer, and go/parser is compiled in from
that release. L4YAML is the revision in `gate/vendor/l4yaml/PIN`, and Lean is the release in
`lean-toolchain`. `lake build --no-build` checks on every run that the parser is built from the
vendored sources with that Lean. There is no
network: the module has no requirements, and `GOPROXY=off`. The versions are in the summary line
and in no file, so a tool bump that changes no observation changes no corpus.

**Determinism.** The bytes are a function of the case bytes, the Go release, the Lean release, L4YAML
and the source of `eval/oracle/`. A second run writes nothing.

**The trace labels.** [`trace/`](trace/README.md) holds the hand labels of the first Go gRPC trace.
`refresh.sh` does not write them.

**The Lean import labels.** [`leanimport/`](leanimport/README.md) holds the hand labels of Lean
imports and their Lake providers. `refresh.sh` does not write them either.

**The Lean declaration labels.** [`leandecl/`](leandecl/README.md) holds the hand labels of the uses
of three Lean declarations, with their proof dependencies. `refresh.sh` does not write them either.

**The Lean impact labels.** [`leanimpact/`](leanimpact/README.md) holds the hand labels of Lean import
paths and module impact. `refresh.sh` does not write them either.
