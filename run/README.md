# Who depends on this repository?

`mitos scan` checks pinned Git repositories and saves what it found as one
file, `snapshot.jsonl`. `mitos providers` reads it and shows each declaration with its
consumers and source positions. Use `mitos consumers` to find
a specific key, `mitos explain` to inspect one directed pair and `mitos graph` for
everything, unresolved requirements included. Each prints text, or JSON with `--json`. For Lean code,
`mitos impact` lists the files that a change can reach and `mitos path` the imports
that lead from one file to another. `mitos trace` follows one Go gRPC call to its servers and its configured target. Check the
saved evidence against trusted inputs with `mitos verify`. The snapshot holds
no answer: every command derives its answers from the evidence when it reads the file.

## What you need

- **Read a snapshot.** The built `mitos` executable and the file are enough.
  `providers`, `consumers`, `explain`, `graph`, `trace`, `imports`, `impact` and `path` run offline, without a checkout,
  Lean, Git, GitHub credentials or a running service.
- **Scan or verify.** Run from the Mitos root on Linux as a non-root user with Git,
  Bash, GNU coreutils and bubblewrap with unprivileged user namespaces.
  Keep the pinned Lean toolchain, Lake, core packages, built `mitos-gate` and
  the plugin workspace available. The gate checks the plugins' inputs
  and builds workers on demand. Fetching remote pins needs network access
  unless the local clones already contain them.
- **Build or contribute.** Follow [local setup](../docs/process.md#4-local-setup)
  to install the toolchain and enable the sandbox. The commands below build
  the gate and `mitos`. The [acceptance process](../docs/process.md) and proof
  checks are for authors. The optional independent evidence replay uses
  Git, jq and the standard Unix tools listed in [check-evidence.sh](check-evidence.sh).

The `mitos-run` program is gone (#1366). `mitos scan` takes the arguments of `mitos-run graph` and gives the
same snapshot and exit codes, and its messages start with `mitos:`. A new build of `mitos` can cause a
result-cache miss because its entries include a digest of the executable.

## Local example

Build once and make two local Git repositories using the runner's fixtures.

```sh
lake build mitos-gate
lake --dir run build mitos
export PATH="$PWD/run/.lake/build/bin:$PATH"
d=$(mktemp -d)
head -n 1 run/repos.tsv > "$d/repos.tsv"
run/RunTest/mkfixtures.sh "$d" |
  awk -v d="$d" '$1=="web" || $1=="sdk" {print $1 "\tfile://" d "/" $1 "\t" $2 "\tMIT"}' >> "$d/repos.tsv"
```

Scan and read the result with one command. Each scan needs a new output directory.

```sh
mitos scan --repos "$d/repos.tsv" --out "$d/both" && mitos graph --snapshot "$d/both/snapshot.jsonl"
```

Read `web -> sdk` from consumer to provider. The requirement in web's
`go.mod` and the module declaration in sdk's `go.mod` share the path
`example.com/sdk`. The view gives both commits and zero-based UTF-8 byte
offsets plus lengths. The assumptions name the extractors behind the edge.
The text replaces characters outside printable ASCII with `?`. Use `--json` or snapshot.jsonl
for exact text. Check the two lines and replay the snapshot's field spans against Git.

```sh
git -C "$d/web" grep -nF example.com/sdk HEAD -- go.mod
git -C "$d/sdk" grep -nF example.com/sdk HEAD -- go.mod
run/check-evidence.sh "$d/repos.tsv" "$d/both/clones" "$d/both/snapshot.jsonl"
```

Drop sdk from the input. The web requirement now appears as
`Unresolved Go module declaration [go-module] example.com/sdk`. The fixture also contains deliberately unreadable
paths and an unrelated toy requirement.

```sh
head -n 2 "$d/repos.tsv" > "$d/web.tsv"
mitos scan --repos "$d/web.tsv" --out "$d/one" && mitos graph --snapshot "$d/one/snapshot.jsonl"
```

## Query a saved snapshot

Use the snapshot of the two-repository scan. No query runs a new extraction.

```sh
mitos consumers example.com/sdk --snapshot "$d/both/snapshot.jsonl"
mitos explain web sdk --snapshot "$d/both/snapshot.jsonl" --json
```

`mitos --help` lists the commands and `mitos <command> --help` their arguments. Every query takes
its file as `--snapshot <file>`.

- **Consumers** matches the exact provider identity key. The output lists
  distinct consumer repositories in sorted order, then every match and every reference to the
  key that has no provider. `--kind go-module` takes that kind of key alone. If several declarations fit one
  reference, it says `Conflict` and shows all matches, and none is confirmed. A declaration with
  zero consumers is different from a missing provider.
- **Explain** takes the consumer repository name first and the provider
  name second. It shows every edge for that pair. Each edge
  distinguishes a direct match from one through a binding and lists
  the requirement, any intermediate facts, the provision and assumptions.
- **Providers** lists each repository with a declaration, used or not, with its consumers.
  It and `explain` give the number of references without a provider, and `mitos graph` lists them.
- **Scope.** A query reads the whole scan and counts references of every scope. `--scope runtime,build` counts
  those alone. Declarations are listed in any scope.
- **The first lines** name the snapshot by the SHA-256 of its bytes and give what the scan read and could not read.
  `Incomplete coverage` means that a gap of the scan, anywhere, could hide an answer.
- **JSON.** `--json` prints the same answer as one document on one line, with the
  [fields of version 1](../docs/architecture.md#response-fields-version-1). The text is made from it and nothing
  else. It lists every gap of the scan with its evidence, so on the 13 pinned repositories no document is below
  300 KB. `imports` has no JSON yet.
- **Interpretation** depends on the extractor. A `go-module` identity can
  come from a declaration in a manifest or an import in Go source.
  A workflow reference (`gha-uses`) and an environment read (`env`)
  describe source text. None proves what was built, run or deployed.
- **Imports** (`mitos imports --snapshot <file>`) lists each Lean import as the
  build contexts of the scan answer it: for each context that builds the file, the
  files that can provide the module, the library that maps each one and whether the
  answer is confirmed, or why there is no file. An import in a file that no context
  builds is listed apart. A context with a `lakefile.lean`, a package that the scan
  does not hold, or a repository with a link or a submodule is incomplete, so none of
  its answers is confirmed. A `lakefile.lean` is a program, and no command runs it. Its
  package has the libraries that [lakefile-reviewed.tsv](lakefile-reviewed.tsv) lists for
  the file's Git blob, or none. When a new pin changes such a file, someone has to read it
  again and update the row, or the imports of that package have no known library.
- **Exit status** is 0 for an answer, including missing or
  conflicting providers, no matches and incomplete coverage. An unreadable
  file exits 1 (`unreadable_snapshot`). Invalid arguments (`invalid_request`), a file that is not a snapshot
  exactly as a scan writes it (`malformed_snapshot`), unsupported versions (`unsupported_snapshot_version`) and a
  scan that did not look for a type that the rules read (`incomplete_scan`) exit 2. The message goes to standard
  error, and with `--json` standard output has one document with the code. These queries trust the evidence in the file. Keep the scan
  status and check gaps before drawing conclusions from an empty answer.

## Where does a gRPC call go?

`mitos trace` takes the place of one call in Go code that no tool generated: its repository, its file and one byte of it.
`grep -bo` prints the byte.

```sh
grep -bo 'client.NodePrepareResources' pkg/kubelet/cm/dra/plugin/dra_plugin.go   # in the pinned Kubernetes
mitos trace --snapshot snapshot.jsonl --repo kubernetes --path pkg/kubelet/cm/dra/plugin/dra_plugin.go --byte 3848
```

- **Six questions.** The operation that the call asks for, its declaration in a `.proto` file, the servers that register it, the
  methods that handle it, the target that the deployment files of one environment configure, and the source of that
  target. Each has its own answers and is `confirmed`, open or a conflict by itself.
- **`--env production`** names the environment of the last two. Without it they stay open, and the text gives the names that
  the scan has. Nothing is chosen for you.
- **Evidence.** A line under each answer gives its rule and its observations as `#` and an id. `Evidence` has one line for each,
  with its file, its bytes and what it says. `--json` has the same ids.
- **`Open`** says why a question has no answer, or why its answer is not confirmed. A line such as `no repository of the scan
  is known to be the release in the requirement of google.golang.org/grpc v1.82.1` asks for a pin and a row in
  [releases-reviewed.tsv](releases-reviewed.tsv). The short text counts the places where the rules stopped. `--all` lists them.
- **Several calls on one byte.** The name of the function that makes a client belongs to each call on that client. The
  text then lists the calls. Take a byte of the method's name.
- **A call into another repository.** [probe-repos.tsv](../eval/oracle/trace/probe-repos.tsv) pins Kubernetes with the grpc release that it requires. The
  [report](../reports/phase-4-trace-probe.md) follows its health probe and says what stays open.
- **No call at the byte.** Mitos reads a call only where its client is made and used in one block of a function, and most code
  gets its client from a parameter, a field or another function. So when it reads no call there and the file imports a generated
  client, the text says that there may be one, and names the methods of each client. Compare the name at the byte with
  them. It is a warning about the file and never says that a call is there. `clients` has the same in JSON. An import that
  Mitos cannot follow to generated code in the scan gives no warning, such as one into another repository
  whose release the scan does not know.
- **Limits.** It follows clients and servers of generated Go code. A call that names its method in a string has no
  operation. The deployment files are small YAML files of [one form](../examples/acme/Models/DeployBinding.lean), so on the 13 pinned
  repositories no call has a target. No answer shows that a call was made or that a service runs.

## What can a change to a Lean file reach?

A scan of a repository with a Lake file holds its Lean imports. These two commands follow them.

```sh
mitos impact mitos/core/Mitos/Core/Fact.lean --snapshot snapshot.jsonl --context mitos/run
mitos path mitos/run/MitosRun/Tables.lean batteries/Batteries/Data/List/Lemmas.lean --snapshot snapshot.jsonl --steps 4
```

- **Impact** lists each file that has a route of imports to the one you name, once, the nearest
  first. The number is the length of its shortest route. The list says what to inspect. It does not
  say that one of the files breaks.
- **Path** lists the routes from the first file to the second: the shortest ones, or all of at most
  `--steps <n>` imports. It says whether there are longer ones, and it lists none when there are more
  than 1,000. An import that stands on every known route is named apart. One route alone does not
  show that an import is needed.
- **A file** is `<repository>/<path>`, with the names of `repos.tsv`. A module name is not enough, since
  two files can share one. `mitos impact <repository>` asks about a whole repository. Each hop
  between repositories stands alone there, so no single route of files has to join them.
- **A build context** is a folder with a Lake file, and each has its own answer. Without `--context`,
  every context that holds the file answers. A context that does not hold it says `unknown`, which is not
  the same as an empty list.
- **Confirmed** means that some route has only imports with one possible file, in a context where
  every package is known. A context that needs a package outside the scan, or one with a
  `lakefile.lean` such as Mathlib, confirms nothing.
- **By name only** counts the files that no build holds and that name one of the listed modules, such
  as test inputs. Nothing says what such a file can see, so they are no answers.
- **Not seen** counts what could hide an importer: files in no build, headers that were not read,
  imports that are not settled and packages that are not known.
- **`--all`** shows each import, file and gap that the short text counts, with its scope,
  extractor and library. A byte is that of the word `import`, as in `mitos imports`.
- **`--json`** prints the answer as one document, with [each part named](../docs/architecture.md#answers-about-lean-imports).
  It always holds what `--all` shows, and the text is made from it. On a scan of
  Mitos alone, half of 121 questions gave less than 156 KB, and a whole repository in every context gave 2.3 MB.

The exit status is that of the other queries. A name that is no context of the snapshot (`invalid_request`),
and a scan whose plugins do not look for Lean imports (`incomplete_scan`), exit 2.

## Verify a saved snapshot

Use the same trusted inputs and plugin workspace as the scan. The snapshot
supplies no Git URL, commit to fetch, executable or cache location. Both modes
need the scan prerequisites. They read pinned Git blobs and call the built-in
gate to digest the current plugins and select files. Each runs in a temporary
directory and leaves the saved file untouched.

```sh
mitos verify "$d/both/snapshot.jsonl" --repos "$d/repos.tsv" --clones "$d/both/clones"
mitos verify "$d/both/snapshot.jsonl" --repos "$d/repos.tsv" --clones "$d/both/clones" --rescan
```

Both modes build the whole snapshot again and accept the file only when it is equal, so
nothing in it goes unchecked: the repositories, plugin digests, types, blobs, roles, exclusions,
skips, spans, texts and ids. On success they print the SHA-256 of the checked bytes, as
`sha256sum` gives it. Nothing marks the file itself as verified.

- **Supplied observations** takes only the marks from the file, for the files that the
  workspace's models select. It checks each file's marks again, in scan order, and reads the
  text of each field from its UTF-8 byte span in the pinned blob.
  A consistent subset can pass. An author could delete a requirement and correct
  the counts and ids, or propose a different admissible mark.
- **Full rescan** independently extracts marks from every selected input
  with every plugin. Even duplicate contents go through separate
  per-file sandboxes. A requirement omitted from the snapshot now causes
  a mismatch. This verifies the scan under the current extraction policies.
  Both modes display the remaining coverage gaps for policy skips such as
  oversized blobs or unreadable paths.
- **Types** come from each model's reviewed `types` declaration: the
  name, scope and fields of every observation the model can state, and how its key
  is made from the fields. Gate 6 proves that it covers them. A scan and a verification both
  read it from the plugin's worker with `mitos-gate extract types`, never from
  the file. Both stop when the types contradict each other. A scan refuses a file
  that has a mark of an undeclared type or shape, or two marks of one type at the same site,
  and no command reads a snapshot that has one. A declaration gives the scope
  before the file's role narrows it, so an observation in a test file has scope
  `test` although no model declares that scope. Use `--rescan` to establish which
  marks the plugins actually emitted.

A plugin is its name and input digest. A verifier accepts a snapshot
only for the plugin digests it computes, so a snapshot made before a plugin's
inputs changed needs a new scan.

A private `--worker-cache` can reuse compiled
workers. Both modes refuse `--result-cache`, `--gate` and `--out`.
Use the [independent Git checker](check-evidence.sh) for a separate check of the blobs,
ids and spans.

| Exit | Meaning |
|---|---|
| 0 | The named mode succeeded. The summary identifies its scope and any policy skips. |
| 1 | The snapshot differs from what the trusted inputs give, or a file in it failed. Check the named mismatch, such as `the number of observations differs: GoMod, web, go.mod`. |
| 2 | Verification could not run to completion. Check arguments, the file's format, available Git objects, workspace and gate diagnostics. |

### Expected pairs

A set of designated files and the pairs that they must give belong to the evaluation, not to a
scan. `scan-report` derives them from a saved snapshot, with no clone, worker or network. It
writes `report.json`, with every observation and edge for a reader without Lean, and the counts as
`report.md`, and exits 1 when a designated file has another blob or the pairs differ.

```sh
lake --dir eval/score build scan-report
eval/score/.lake/build/bin/scan-report results/snapshot.jsonl --out results/report \
  --pinned eval/oracle/testdata/upstream/GoMod --expect run/pinned-pairs.tsv
run/check-evidence.sh run/repos.tsv results/clones results/snapshot.jsonl results/report/report.json
```

With the report, the checker also derives each key, site and edge again.

## How a scan runs

`mitos scan` runs every plugin in the workspace. It can start up to four concurrent
`mitos-gate extract run` calls for one plugin at a time. Use `--jobs 1` for serial
execution on a constrained host. The supported limits are 1, 2, 3 and 4. The choice
affects throughput and peak resource use. Each fresh extraction gets its own sandbox.

```sh
mitos scan --repos "$d/repos.tsv" --out "$d/serial" --jobs 1
cmp "$d/both/snapshot.jsonl" "$d/serial/snapshot.jsonl"
```

The runner requests each selected object ID once per repository through a buffered
Git batch. It decodes each selected regular file once. Plugins selecting the same
path use the same numbered work file, written only if a worker needs it.

On a first scan, the standard gate runs once per distinct file content within
each plugin. Workers see only bytes. After a successful extraction the runner
rechecks the marks for each copy and attaches its own repository, commit and path.
If the first worker fails or returns invalid marks or spans, its result remains
visible and each other copy runs independently. A custom `--gate` receives every
file. Separate plugins never share extraction results.

For example, a Go file without `Getenv` or `LookupEnv` cannot produce a
GoEnv mark. A fresh scan still asks the worker. A successful empty
reply records `read` with nothing found. A timeout records `failed` and
makes the scan exit 1. A missing reply or a gate refusal aborts the scan
with exit 2. Inferring success from the bytes would hide these failures.
The [GoEnv experiment](../eval/score/GoEnvBench.md) measures the cost of
those launches separately.

For a fixed set of inputs and worker outcomes, the order of files, marks and observation ids
is the same at every job count. The scheduler divides each path list into contiguous
groups. It adds a gate call only when each group will contain at least 48 files.
The first split is at 96 files. Small scans still make one call per nonempty list.
Every call has a separate path list and shares the compiled worker cache. The runner
waits for all calls in the group before reporting a failure or cleaning up.

| Module | Responsibility |
|---|---|
| [Cli](MitosRun/Cli.lean) | Parse commands and write the snapshot. |
| [Arguments](MitosRun/Arguments.lean) | Say what the offline commands take, and turn it into a question. |
| [Answer](MitosRun/Answer.lean) | Answer a query from the bytes of a snapshot, with the proved programs of the core. |
| [Impact](MitosRun/Impact.lean), [ImpactAnswer](MitosRun/ImpactAnswer.lean) | Answer what a Lean import can affect, in the form of a query response. |
| [AnswerText](MitosRun/AnswerText.lean) | Say an answer in words. |
| [Verify](MitosRun/Verify.lean) | Build the snapshot again from its marks or from fresh ones, and require a clean, equal one. |
| [Pipeline](MitosRun/Pipeline.lean) | Plan the scan, read pinned Git objects, and gather results. |
| [Execution](MitosRun/Execution.lean) | Partition work, bound concurrency and restore input order. |
| [ResultCache](MitosRun/ResultCache.lean) | Reuse successful marks by file content and restore scan order. |
| [Extract](MitosRun/Extract.lean) | Call the gate and decode its protocol. |
| [WorkerResponse](MitosRun/WorkerResponse.lean) | Check the response against the requested files and classify failures. |
| [Gathered](MitosRun/Gathered.lean) | Give each file its record and number the marks in one snapshot. |
| [View](MitosRun/View.lean) | Derive the edges, unresolved requirements and gaps from a snapshot. |
| [Report](MitosRun/Report.lean) | Say the same as JSON and Markdown for the evaluation, with the designated files. |

## Repeat a scan

Use a private directory outside the repositories. The worker cache saves compiled
executables. The result cache saves one entry of successful marks per plugin.
Either flag works on its own. Omit the result cache to extract from scratch.

```sh
for pass in first second; do
  mitos scan --repos "$d/repos.tsv" --clones "$d/clones" --out "$d/$pass" \
    --worker-cache "$d/workers" --result-cache "$d/results" --jobs 4
done
cmp "$d/first/snapshot.jsonl" "$d/second/snapshot.jsonl"
```

With `--result-cache`, the runner streams the selected bytes to Python 3.8+
(`-I -S`, standard library `hashlib`) for SHA-256 before staging. An all-hit
scan needs no worker input files. If the helper is unavailable, the runner stages
the inputs and uses `sha256sum`. Both paths check the current bytes.

Stderr reports the number of inputs served from the cache, fresh inputs
before sharing, duplicate calls avoided and the total number of staged files. Every scan
selects paths through the gate, checks each plugin's inputs digest, reads pinned blobs and
builds the snapshot anew. A worker sees only file contents. Identical bytes can reuse marks
even after a rename. The current repository, commit and path always come from Git, and the
role from the model.
The runner rechecks mark order, uniqueness and spans against the current input.
Empty successes can hit. Failed workers and refused marks have to run again.

An entry matches the SHA-256 digests of the input bytes, plugin inputs,
runner and gate. A changed plugin, model or binary invalidates that plugin’s entry.
A missing or damaged entry falls back to extraction. A refresh replaces the
entry with successful results from the current scan. The cache stays bounded
to one entry per plugin. Concurrent writers can cause misses.

**Trust the cache directory as you would the local build.** Checksums detect
accidental corruption. Anyone who can replace both files can forge a result.
Keep it private, avoid caches supplied by a repository or an untrusted CI job,
and omit `--result-cache` for an independent replay. The runner rejects combining
it with a custom `--gate`. The on-disk data under `mitos-results-v2/` contains
digests and mark metadata, including source positions.

## Read the real sample by provider

If you followed the [quickstart](../README.md#scan-repositories), reuse
the saved snapshot. Only the optional source check needs the clones.

```sh
snapshot=results/snapshot.jsonl
clones=results/clones
```

To produce a fresh sample instead, run these commands from the Mitos
root after building the CLI and gate.

```sh
d=$(mktemp -d)
mitos scan --repos run/repos.tsv --out "$d/sample"
snapshot="$d/sample/snapshot.jsonl"
clones="$d/sample/clones"
```

### From a repository name to a module path

Suppose you know the repository as `grpc`. In the offline listing, find
`Provider grpc` and read the declarations beneath it. Here `grep` narrows
the long listing to that line and the root `go.mod`.

```sh
mitos providers --snapshot "$snapshot" | grep -E '^Provider grpc |declares .* at grpc@[^:]*:go.mod'
```

```text
Provider grpc | consumers (9): argo-cd, etcd, gh-cli, go-redis, grpc, kubernetes, prometheus, traefik, zap
  declares Go module declaration [go-module] google.golang.org/grpc at grpc@c9ab42cdb0a2b3e7b9d5510ebbc999638ee41eb7:go.mod bytes 7+22
```

The text after `[go-module]` is a key for `consumers`.
A consumer and the provider are the arguments for `explain`, in that order.

```sh
mitos consumers google.golang.org/grpc --snapshot "$snapshot"
mitos explain argo-cd grpc --snapshot "$snapshot"
```

The answers cover every file of the scan. The nine consumers above count
once each, even with many imports and declarations: `explain` lists 68 edges
from argo-cd to grpc, and one of them is a `go.mod` line. The
[20 expected pairs](pinned-pairs.tsv) concern the 13 root manifests alone, which
[`scan-report`](#expected-pairs) picks out.

| If you see this in the sample | What to check |
|---|---|
| `No declaration in this snapshot.` for `consumers grpc` | Use the full module path. A repository name can differ from its key. |
| `No consumer in this snapshot.` for `explain grpc argo-cd` | This asks the reverse question. Put the consumer first. |
| `Incomplete coverage.` | Check the scan exit status and the skipped paths. Both empty answers above can exit 0. |

### What the match establishes

The edge between the two manifests is the one whose `requires` and `provides`
both say `Go module declaration`.

```sh
mitos explain argo-cd grpc --snapshot "$snapshot" | grep -A2 'requires Go module declaration'
```

The GoMod extractor assigns the `runtime` scope to these observations. The
`confirmed` status describes the match in the scan. Establishing use
in a deployed binary requires separate evidence, such as build metadata.

The saved snapshot gives the commits, paths and byte spans. To check
the surrounding text offline, use the local clones from the sample scan.

```sh
git -C "$clones/argo-cd.git" grep -nF 'google.golang.org/grpc ' 94037c4d4e1af4bd0651d37a179fbd9e347e668c -- go.mod
git -C "$clones/grpc.git" grep -nF 'module google.golang.org/grpc' c9ab42cdb0a2b3e7b9d5510ebbc999638ee41eb7 -- go.mod
```

[Argo CD line 119](https://github.com/argoproj/argo-cd/blob/94037c4d4e1af4bd0651d37a179fbd9e347e668c/go.mod#L119)
requests v1.84.0. [gRPC line 1](https://github.com/grpc/grpc-go/blob/c9ab42cdb0a2b3e7b9d5510ebbc999638ee41eb7/go.mod#L1)
declares the module path. The requested version is a field of its own, outside the 22-byte key.
An optional online check connects the sampled gRPC commit to v1.85.0.

```sh
git ls-remote https://github.com/grpc/grpc-go refs/tags/v1.85.0
```

## File roles and exclusions

A worker reads bytes and never sees a path. The model's `classify`
gives each path a class, and the runner attaches it after extraction. Equal
files at two paths therefore keep separate observations, each with its own role.
`classify` runs in the plugin's worker, so a class is as trustworthy as that
worker is. A saved snapshot never supplies one.

| Class | Go files (`GoImport`, `GoEnv`) | Effect on an observation |
|---|---|---|
| `source` | Any `.go` file not named below | Keeps the extractor's scope |
| `test` | Name ends in `_test.go`, or under a folder named `test`, `tests`, `testing`, `testutil`, `testutils`, `mock`, `mocks`, `fake` or `fakes` | Scope `test` |
| `example` | Under `example/` or `examples/` | Scope `dev` |
| `generated` | `.pb.go`, `.pb.gw.go`, `zz_generated.*.go` | Keeps the extractor's scope. Not a production registration |
| `vendored-source` | None | Keeps the extractor's scope. Not a production registration |
| `fixture` | None | Scope `test` |
| `vendored` | Under `vendor/` | Not read, listed in `excluded` |
| `testdata` | Under `testdata/` | Not read, listed in `excluded` |
| `ignored` | A folder or file name starts with `_` or `.` | Not read, listed in `excluded` |

`Mitos.Run.registrations` keeps the production registrations: runtime observations
of a declaring type from source files. It is a definition that no query uses. Edge
resolution matches declarations whatever their role or scope. The rules of a trace have
a check of their own: only a gRPC registration in a source file answers.

The exclusions apply first, then a `_test.go` name, then the example folders, the
test folders and the generated names. So `examples/test/x.go` is an example and
`test/x.pb.go` is a test. The rules are in
[`Models/GoFiles.lean`](../examples/acme/Models/GoFiles.lean) and look at names
only. A test helper outside `_test.go` and the test folders, or generated code under
another name, counts as source unless somebody listed it (below). A production package under a test folder counts as
test. A package that Go builds only when it is named directly, such as one
under `testdata`, is still left out. The policy makes no exception for standard library imports.
`GoMod` treats every `go.mod` as source, even under `testdata`, since the Go
command finds a module by that file name alone (#332). `GhaUses` and
`ToyRequire` also have only source files. `GoGrpcStub` reads the `.pb.go` files, `ProtoRpc`
the `.proto` files, and `GoGrpcClient`, `GoGrpcConn` and `GoGrpcServer` the other `.go` files, all under
the policy of the Go files.
`DeployBinding` reads every `.yaml` and `.yml` file as source, except under `vendor/` and `testdata/`.
A folder named `test` is often the test environment, so it does not change the role.

[`Models/LeanFiles.lean`](../examples/acme/Models/LeanFiles.lean) holds the same kind of policy for
Lean files, which `LeanImport` uses. It reads a copy under `vendor/` as
`vendored-source` and a cheat case, a mutant or a file under `testdata/` as `fixture`.

[test-files-reviewed.tsv](test-files-reviewed.tsv) lists files that a person read and that are test code
although their path does not say so, such as a stub server in a folder `stubserver`. A row gives the
repository's URL, the commit at which the file was read, its path, its Git blob and the reason.
`scan` and `verify` then give the file the role `test` for every plugin that reads it, whatever the
commit, as long as the URL, the path and the blob are those of a row. A row can do nothing else.

- **A row that is wrong about its own commit** stops the scan.
- **A listed file that has changed** keeps the role of its path until somebody reads it again and adds a
  row. The scan names it on standard error.
- **A repository without a row** keeps the roles of its paths. A server that looks like the only one there
  is the only one outside the test folders.
- **After a change of a row**, `verify` says that the role differs for an older snapshot that holds the file.

[releases-reviewed.tsv](releases-reviewed.tsv) lists what a person read about the modules of a pinned
commit, which no file of the commit says. `scan` writes the rows for its pins into the snapshot, and `verify`
reads the same list. A row counts for its repository at its commit alone.

- **A `release` row** gives the version that the module of a `go.mod` has at that commit. Read it off the
  tag that names the commit. The rules of a trace need it to follow a requirement of that version into the
  repository.
- **A `folder` row** gives the repository and the `go.mod` that a `replace` with a folder outside its own
  repository means, such as `../api`. It counts when the scan holds that repository once.
- **A row without its `go.mod`** at the commit stops the scan.
- **A repository with rows for other commits only** is named on standard error. After a pin moves, look the
  new commit up and add a row.
- **After a change of a row**, `verify` says that the list differs for an older snapshot of that commit.

A record with the end `excluded` in snapshot.jsonl names the plugin, repository, path and reason.
An exclusion follows the reviewed policy, so it does not make coverage
incomplete. The end `skipped` marks the gaps, such as links and oversized blobs, with the role in
which a worker would have read the file.

## The snapshot format

snapshot.jsonl is version 6. Versions 1 to 4 were those of `graph.json`, and version 5 held no releases. The commands refuse
every other version with `unsupported_snapshot_version` and ask for a new scan. The first line is the
manifest, and each later line is one record. The schema is `lines` in
[`Core/Snapshot/Schema.lean`](../core/Mitos/Core/Snapshot/Schema.lean), and one snapshot has exactly
one file, byte for byte.

| Line | What it holds |
|---|---|
| Manifest | The versions, the repositories with URL, commit, licence and what [releases-reviewed.tsv](releases-reviewed.tsv) says of that commit, each plugin with its inputs digest and declared types, and the counts |
| `file`, `read` | One plugin's reading of one file: role, blob and the observations found, each with an id and its fields with byte span and text |
| `file`, `failed` or `refused` | A file whose worker failed, or whose marks were refused, with the reason |
| `file`, `skipped` or `excluded` | A path that no worker was given, with the reason, and the role of a skipped one |
| `build` | One Lean build context: a folder with a `lakefile.toml` or `lakefile.lean`, its toolchain, its packages with their targets, the known files, and each Lake file and `lean-toolchain` it was read from, by blob |

Edges, keys, scopes and unresolved requirements are not in the file. A command derives
them, so a snapshot cannot claim an answer that its evidence does not give.

The rules of dependencies are `Mitos.Rules.Go.table` in the core. An import joins only a module with
exactly its path. The rules of a gRPC trace are `Mitos.Rules.Source.table`, over the `go.mod` files of
the snapshot and its rows of [releases-reviewed.tsv](releases-reviewed.tsv). A Lean import is asked
about in each build context of the snapshot, by the rules of
`Mitos.Rules.LeanImport.table` over those contexts. The scan reads each context with the decoders
of the pinned Lake and runs no Lake file; `verify` reads them again from the pins. Both take what a
person read in a `lakefile.lean` from [lakefile-reviewed.tsv](lakefile-reviewed.tsv), so after a change
of a row there, `verify` finds that the build contexts of an older snapshot that holds that file differ. A snapshot says which version of the rules it was made for, and the commands refuse
one of another version.

An observation that no rule takes and that is not unresolved has no place in an answer. A scan and
`verify` count them by type as `Outside the rules`, and report.md counts them as `unused`.
A new model needs a rule in the table before its observations give edges.
A `lean.import` counts as answered: each one is asked about in a build context or listed as in
none. When the contexts repeat a name or a library, they give no answer, and the imports count here
again. No rule takes `lean.header`, so each Lean file read adds to the count.
A type that `mitos trace` reads does not count for a scan and `verify`, when the scan looked for every type of a trace. report.md is
about dependencies alone, and counts it. A gap type counts as a gap instead. A YAML file that holds both `environment` and
`workload` as words gives at least one fact, even when only its prose does. It may be a `deploy.binding-gap`.
`go.replace` always counts here: the rules of dependencies do not apply a `replace`, so an edge through
a replaced module can name the wrong provider, which each answer says and the count shows.

## When a provider is missing

Read the full-scan counts first. A skipped path never reached a worker.
A failed worker or refused marks leave a gap. Look for records whose `end` is
`skipped`, `failed` or `refused`, and for `unnamed` in the manifest, which counts
the paths that are not UTF-8. A gap observation is a form that its model
recognizes but does not resolve, counted as an unsupported form. `--json` lists each gap.
Unresolved requirements were admitted but lack a match in the scan.

Keep the original scan exit status. Skips and unresolved requirements can
occur even on exit 0. Exit 1 writes a snapshot in which a file failed or was refused, and
`mitos verify` never accepts it. Exit 2 aborts the scan and leaves none. A query reads
the evidence as supplied and cannot authenticate it.
A query exits 0 after an answer, 1 for a missing file
and 2 for a file that is not one.
