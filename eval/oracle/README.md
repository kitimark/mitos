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
- It needs Go at the release in `eval/diff/.go-version` (1.24.7) on `PATH`. For a GhaUses or
  DeployBinding corpus, it also needs Lean and a current `lake build L4YAML.Parser.Composition`, which
  `lake build` includes. For a LeanImport corpus it needs that Lean only. It uses no network.
- It prints one line per corpus on stdout: `<M>: <n> cases, <r> rows, <state> (<tool>)`, with
  `<state>` `written`, `unchanged` or, under `--check`, `differs` (then the diff follows), and
  `<tool>` `go1.24.7`, `lean 4.37.1` or `lean 4.37.1, L4YAML 37d8025e`. A corpus that is not
  refreshed prints `<M>: not refreshed, <reason>`. Each refused case goes on stderr, as `<M>/<case>: <reason>`.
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
  | LeanImport | `lean.import` | `public`, `meta`, `import`, `all`, `name`: the modifiers that the import has |
  | | `lean.header` | `end`, `module` and `prelude` when the header has them |
  | | `lean.header-invalid`, `lean.header-unsupported` | `at` |
  | GoGrpcStub | `grpc.stub-method` | `package`, `constructor`, `client`, `method`, `constant` when the call names one, `operation` |
  | | `grpc.stub-gap` | `package`, `constructor`, `client`, `method` |
  | | `grpc.stub-service` | `package`, `register`, `descriptor`, `service` |
  | GoGrpcClient | `grpc.client-call` | `client` for a variable, `package`, `constructor`, `receiver` for a variable, `method` |
  | | `grpc.client-gap` | `constructor` |
  | | `grpc.raw-call` | `receiver` when a name stands before the last dot, `call` |
  | GoGrpcConn | `grpc.connection` | `dial`, `conn`, `key`, `constructor` for a constructor call, `use` |
  | | `grpc.connection-gap` | `constructor` for a constructor call, `use` |
  | | `go.main` | `package` |
  | GoGrpcServer | `grpc.registration` | `package` when the call names one, `register` |
  | | `grpc.registration-gap`, `grpc.handler-gap` | `register` |
  | | `grpc.handler` | `register`, `package` when the type has one, `type` |
  | | `go.method` | `package`, `type`, `method` |
  | ProtoRpc (written by [`protorpc/`](#protorpc), not by this tool) | `proto.rpc` | `package` when the file has one, `service`, `method` |
  | | `proto.rpc-gap` | `method` |
  | DeployBinding | `deploy.workload` | `environment`, `workload`, `program` |
  | | `deploy.binding` | `environment`, `workload`, `key`, `service` |
  | | `deploy.binding-gap` | `environment`, `workload`, `key`, `at` for an item, `environment`, `workload`, `at` for an entry, `at` for a file |

- text: the value that the tool reads, after unquoting and unescaping. It is not the source text.
  It is non-empty, valid UTF-8, and has no character U+0000 to U+001F or U+007F. A case with a text
  that breaks this rule is refused. Only `end` of `lean.header` and `at` of `lean.header-invalid` may
  be empty, because each names a place: where the header ends, and where Lean stops.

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
- **GoGrpcStub** (`gogrpcstub.go`): the same parse.
  - A *constructor* is a function `New…Client`, with something between, that returns `&T{…}`. The
    methods with a named receiver `*T` are read when the file has exactly one constructor of `T`.
    Each gives one row.
  - The row is a `grpc.stub-method` when the method makes exactly one call `c.cc.Invoke(ctx, name,
    …)` or `c.cc.NewStream(ctx, desc, name, …)` on its receiver `c`, and the name has a value here:
    a string literal, or a constant that the file declares at package level with a string literal.
    `operation` is the literal's value after `strconv.Unquote`. go/parser's object resolution tells a
    package-level constant and the receiver from a local name that shadows them.
  - Every other method of `T` is a `grpc.stub-gap`: a call of `grpc.Invoke` or
    `grpc.NewClientStream`, which the stubs of 2017 make, no call or two, a call in a function
    literal, which is another function, and a name that is a variable, a concatenation, an empty
    string or a constant with no literal of its own or of another file.
  - A function `Register…Server` gives a `grpc.stub-service` when it makes exactly one call
    `x.RegisterService(&D, srv)`, and `D` is a package-level variable that the file declares as
    `x.ServiceDesc{…}` with a `ServiceName` that is a string literal, and assigns nowhere else.
  - It checks no types, so it does not ask whether `cc` is a gRPC connection. A client that another
    generator writes in the same form gives rows too.
- **GoGrpcClient** (`gogrpcclient.go`): the same parse, and go/types of the same release on that one
  file (`goscoped.go`), which tells what each name of the file means. It reads no other file and no
  import, so it knows no type from outside. A name `q` that the file does not declare counts as an
  imported package, because the last part of an import's path need not be its package's name. go/types
  skips some code that it cannot type, such as a function literal in a map with a key of an unknown
  type. There go/parser's object resolution answers. Parentheses around a form make it another form.
  - A *constructor call* is a call `New…Client(conn)`, with something between and one argument. A
    conversion to a type of that name is no call.
  - `x := q.NewAClient(conn)`, a statement of its own in a block or a clause body, also after a label,
    sets the client `x`. Each call `x.M(…)` gives a `grpc.client-call`, in nested blocks and function
    literals too. It gives none when code in the block assigns `x` or takes `&x`.
    `q.NewAClient(conn).M(…)` gives a row without `client` and `receiver`.
  - A `grpc.client-gap` is a constructor call that gives no such row, or whose `x` is also used in
    another way: passed on, returned, compared, or as `x.M` with no call. `x` as the key of a literal of
    an unknown type `q.T{x: 1}` is the name of a field. `q.NewAClient` with no call, for any `q`, is a
    gap too, and a `NewAClient` alone is not.
  - A `grpc.raw-call` is any call `….Invoke(…)` with at least four arguments or `….NewStream(…)` with
    at least three. Nothing says that the receiver is a gRPC connection.
- **GoGrpcConn** (`gogrpcconn.go`): the same reading of names and forms.
  - A file whose package clause is `main` gives one `go.main`.
  - A file that imports `google.golang.org/grpc`, under any name, also `_` and `.`, gives one row for each
    use of a connection. A use is a constructor call, as for GoGrpcClient, or a raw call `r.Invoke(…)` or
    `a.r.Invoke(…)`, whose receiver has a name. `use` is the first token of the constructor's argument, as
    the source spells it, or the name `r`. A file without that import gives neither row.
  - A use is a `grpc.connection` when its whole argument or receiver is a variable `x` that a dial before it
    sets. A dial is `x, err := grpc.NewClient(os.Getenv("KEY"), …)`, a statement of its own in a block or a
    clause body, also after a label. `Dial` counts too, and `DialContext`, whose target is its second
    argument. `x` may be new or, as `:=` allows, a variable of the same scope: a parameter or a named
    result counts. `grpc` and `os` are the names that the file's imports give the two packages, where nothing
    shadows them. A dot import gives none. The key is one string literal that is not empty, and `key` is its
    value. Each argument after the target is exactly `grpc.WithTransportCredentials(…)`, and none is
    spread as `opts...`.
  - Every other use is a `grpc.connection-gap`. So is one whose `x` other code may set. A change of `x` is an
    assignment to `x` or `*x`, in a `range` or a `select` too, or `&x`, and `&*x` is none. Any change after
    the dial counts, also one after the use. Before the dial, only `&x` counts, and a change in a function
    literal that does not hold the dial: the dial overwrites the others.
  - When the dial sets a variable that was there before, a use in a function literal that does not hold the
    dial is a gap too. The literal can run after a `return` has set a named result, or after a `goto` has led
    back to an assignment before the dial.
- **GoGrpcServer** (`gogrpcserver.go`): the same reading of names and forms.
  - A call `Register…Server(…)` or `q.Register…Server(…)` is a `grpc.registration`, and one through
    another selector, or of a name `Register…Server` that the file declares as a variable, a
    constant or a parameter, is a `grpc.registration-gap`. So is each use of such a name that is no call, and
    `x.RegisterService` with an argument or with no call. A declaration is no use, also with its type in
    brackets, as in `var RegisterAServer(T)`, and neither is a name that stands for a type. A method
    named `RegisterService` that passes on its own first parameter, unchanged, gives no row.
  - Each of these calls gives one `grpc.handler` or one `grpc.handler-gap`. The type is read from a
    second argument of two, not spread as `x...`, that is `T{…}`, `&T{…}`, `p.T{…}` or `&p.T{…}`, a variable that a statement
    `x := …` sets to one of them, or the receiver of the method around the call. `T` is a type that the
    file declares at package level or does not declare. An alias counts under its own name. A variable
    keeps its type in Go, so an assignment to it, or `&x`, changes no row.
  - The first parameter of such a `RegisterService` must keep its value until the call. A change is an
    assignment to the name or `&x`, and not a write to a field. It counts when it stands before the call,
    on another branch too. It also counts when it stands after the call and may run first: in a loop or a
    `goto` around both, or when the call is in a function literal that is not called in place.
  - A `go.method` is a method declaration of a type `T` that is not generic, with a name that starts
    with `A` to `Z` and `error` as its last result. The file does not say whether it serves an RPC.
- <a id="protorpc"></a>**ProtoRpc** (`protorpc/`): `github.com/bufbuild/protocompile` v0.14.1 parses
  the case to a FileDescriptorProto. It gives one `proto.rpc` row for each method of each service. It
  resolves no import, type or option, so it accepts some files that `protoc` rejects. A package name
  that is written with whitespace or a comment between its parts gives a `proto.rpc-gap` row for each
  method instead, because no span of the file holds the name. The parser's syntax tree tells this:
  the source of the name is not the name. It refuses a case with a syntax error, two packages, a case
  with no pin and a pin with no case.

  It is a Go module of its own, because this one has no requirements and uses no network. CI and the
  nightly do not run it. After a change to the corpus, run it by hand, with the Go module proxy or a
  filled module cache, and commit what it writes:

  ```text
  eval/oracle/trace/fetch-pins.sh "$PWD/eval/oracle/testdata/upstream/ProtoRpc"
  cd eval/oracle/protorpc
  go test ./...
  go run . [--check] ../../../examples/acme/Models/ProtoRpc/Corpus
  ```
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
- **DeployBinding** (`deploybinding.lean`): one deployment file of a small YAML form says which program
  a workload runs in an environment, or which service each of its environment variables points to:

  ```yaml
  environment: production
  workload: checkout
  env:
    - name: STATUS_ADDR
      service: north
  ```

  The other body is the one line `program: example.test/shop/cmd/a`. The words of the rules:
  - Only LF ends a line. A line that is empty, holds only spaces, or is a comment (`#` after zero or
    more spaces) is skipped everywhere.
  - A scalar is an ASCII letter and then ASCII letters, digits or any of `-._/~+`. It is none of
    `y n yes no on off true false null` in any letter case. A line `X: <scalar>` has one space after
    the colon and nothing after the scalar.
  - A word has no ASCII letter or digit, `_` or `-` next to it, and its letter case counts. The first
    word of a line is its first run of characters that are not spaces or tabs.
  - A file is clean when it has no U+0000 to U+0008, U+000B to U+001F, U+007F to U+009F, U+2028,
    U+2029, U+FEFF, U+FFFE or U+FFFF, and nowhere holds `{{`, also not in a comment.
  - A plain key is one or more ASCII letters, digits, `.`, `_`, `/` or `-`. The safe characters are
    the ASCII letters and digits, the space and `-._/~+:@%=,#$()`. A safe value is zero or more safe
    characters, or the same between two `"` or two `'` with nothing after the second quote.
  - A clean file has a head when its first two lines that are not skipped are `environment: <scalar>`
    and `workload: <scalar>`, and a third one starts with no space or tab. The body is the lines from
    the third on that are not skipped.

  The first rule that fits gives all rows of the file:
  1. A head, and the body is one line `program: <scalar>`: one `deploy.workload`.
  2. A head, and the body is `env:` and then only items, at least one: one row for each. An item is
     a line `  - name: <scalar>` and the lines after it that start with four spaces. The first of
     these has no space or tab as its fifth character. Each is spaces, a plain key, a colon, and
     then nothing or a space and a safe value. None whose fifth character is not a space has the
     plain key `name`. An item whose only other line is `    service: <scalar>` is a
     `deploy.binding`. Any other item is a `deploy.binding-gap` whose `at` is the first word of its
     second line, or its key when it has one line.
  3. A head, and no body line holds the word `environment` or `workload`: one `deploy.binding-gap` for
     each body line that starts with no space or tab. `at` is the first word of that line.
  4. The file, with its comments, holds the words `environment` and `workload`: one
     `deploy.binding-gap` whose `at` is `environment`.
  5. Otherwise there is no row.

  The oracle reads a file from its lines and from the nodes of L4YAML. Under rules 1 and 2 the two
  must agree on the form and on each text, or the case is refused. In an item gap they must agree on
  the key and on whether it has other lines. The oracle also refuses text that is not UTF-8, and an
  L4YAML error under rules 1 and 2, such as `value: a: b`. Files under rules 3 to 5 need not be
  YAML. `findWord_sound`, `findWord_none` and `split_lines` prove that a word is found when it is
  there and that no line of the items is lost.

  One limit: a key that YAML spells with an escape, such as `"environ\u006dent":`, holds no word. Such
  a file has no row, and the `escaped-words` fixture pins this.

- **LeanImport** (`leanheader.lean`): Lean's own parser of the header, with the tokens it has before
  any import, and `ParseImports.main`, the parser that Lake uses. It gives one `lean.import` for each
  import, with the words as the file spells them, and one `lean.header`. When Lean reports an error in
  the header, it gives one `lean.header-invalid` instead, at the word or character of that error. When
  Lean takes the header and Lake gives an error, other imports or another `module`, it gives one
  `lean.header-unsupported` instead, at the first word that they read differently. A file that starts
  with a byte order mark is unsupported too. It refuses a file that is not UTF-8, and
  one with `$x:import`, a quotation that Lean's parser takes for an import. The program shares
  no code with the model `Models.LeanImport`.

  One limit: the model reads names and keywords, and no other token. So the two can differ on a file
  that Lean refuses at a symbol or a literal, such as `import A` and then `@[` with a tab after it, and
  on one with a quotation. The model's docstring lists the forms. No case holds one.

**What the oracle does not evaluate.** A `uses:` value that holds a `${{ }}` expression is a row
as YAML reads it, unchanged: the oracle runs no expression, reads no matrix and resolves no input.
The same goes for a `.` path or a `docker://` reference: the key is the string.

**The corpus that refresh accepts.** The directory is `.../Models/<M>/Corpus`. Refresh checks only
the `<M>/Corpus` part: the name of the directory above `<M>` is not read. `<M>` has an oracle,
or is listed as not refreshed (GoMod, ProtoRpc, ToyRequire). `pins.tsv` lists at least one case, none twice,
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

**Whole repositories.** `refresh.sh --pins` compares a scan with the oracles of GoMod, GoImport, GoEnv and
GhaUses on every file of its repositories, and the answers about dependencies with a join of what the
oracles read (#1363). CI and the nightly do not run it. It takes the clones and the snapshot of a scan
(`run/README.md`), and any number of answers on that snapshot:

```sh
mitos graph --snapshot results/snapshot.jsonl --json > graph.json
mitos explain argo-cd grpc --snapshot results/snapshot.jsonl --json > explain.json
eval/oracle/refresh.sh --pins run/repos.tsv results/clones results/snapshot.jsonl graph.json explain.json
```

- **Files.** Which files each extractor reads, each with its role, and which it does not read and why. The
  program has its own copy of the policy, and takes the test files that a person listed from
  `run/test-files-reviewed.tsv`.
- **Observations.** Each one with its type, all its fields and its file, as often as it stands there. An
  import and a read of the environment are compared by their byte too. The go command and L4YAML give no
  bytes, so `run/check-evidence.sh` has to check those of the others.
- **Answers.** `providers`, `consumers`, `explain` and `graph`: the declarations, each reference with every
  declaration that answers it, the rule, the scope and the status, each reference without an answer, and
  the edges. A `go.mod` that the scan does not read stops the comparison, since it could leave any answer open.
- It prints each difference, 20 of a kind at most. Exit 0 means none, 1 some, and 2 that it could not
  compare. Go 1.24.7 refuses the syntax of a few files that are written for a later Go. The program reads what its
  parser gives of them and names them.

[The report](../../reports/phase-4-extractors.md) has the result on the 13 pins.

**The trace labels.** [`trace/`](trace/README.md) holds the hand labels of the first Go gRPC trace.
`refresh.sh` does not write them.

**The Lean import labels.** [`leanimport/`](leanimport/README.md) holds the hand labels of Lean
imports and their Lake providers. `refresh.sh` does not write them either.

**The Lean declaration labels.** [`leandecl/`](leandecl/README.md) holds the hand labels of the uses
of three Lean declarations, with their proof dependencies. `refresh.sh` does not write them either.

**The upstream files.** [`testdata/upstream/`](testdata/upstream/) checks the oracles of
DeployBinding, GhaUses, GoEnv, GoGrpcClient, GoGrpcConn, GoGrpcServer, GoGrpcStub, GoImport, GoMod,
LeanImport and ProtoRpc on files of the
pinned repositories, such as Kubernetes, grpc-go, argo-cd, etcd, Prometheus, the GitHub CLI, Traefik,
Mathlib and Batteries.
The model corpora hold only cases written here, so no upstream file is committed. Each model has a
folder `<M>/`: its `pins.tsv` names each file by its commit, path, blob and licence,
`trace/fetch-pins.sh` puts the files in `<M>/repos/`, which Git ignores, and `want.tsv` lists the
rows that the oracle reads, with the file's `repository/path` as the case. `TestUpstream`, which
`test.sh` runs, compares them for the nine oracles of this module, and `protorpc/`'s `TestUpstream`,
run by hand as above, compares ProtoRpc. For GoMod the repository column is the case of
`eval/diff/pins.tsv`: `mitos-diff pins` checks each fetched `go.mod` against its pinned hash,
`mitos-diff --refresh-upstream` writes its `want.tsv`, and `scan-report --pinned` takes the designated
files from its `pins.tsv`. No file of DeployBinding has the form that it reads, so four give no row, and
one, whose prose holds both words, gives a gap. No file of GoGrpcConn dials the value of an environment
variable, so they give gaps and no connection. Gate 7 does not run a plugin on these files.

**The Lean impact labels.** [`leanimpact/`](leanimpact/README.md) holds the hand labels of Lean import
paths and module impact. `refresh.sh` does not write them either.
