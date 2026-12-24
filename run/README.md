# Who depends on this repository?

`mitos scan` checks pinned Git repositories and writes `graph.json` and
`graph.md`. `mitos providers` reads the saved JSON and shows the consumers,
source positions and unresolved requirements. Use `mitos consumers` to find
a specific key or `mitos explain` to inspect one directed pair. Check the
saved claims against trusted inputs with `mitos verify`.

## What you need

- **Read a report.** The built `mitos` executable and the report are enough.
  `providers`, `consumers` and `explain` run offline, without a checkout,
  Lean, Git, GitHub credentials or a running service.
- **Scan or verify.** Run from the Mitos root on Linux as a non-root user with Git,
  Bash, GNU coreutils and bubblewrap with unprivileged user namespaces.
  Keep the pinned Lean toolchain, Lake, core packages, built `mitos-gate` and
  the plugin workspace available. The gate checks the plugins' inputs
  and builds workers on demand. Fetching remote pins needs network access
  unless the local clones already contain them.
- **Build or contribute.** Follow [local setup](../docs/process.md#4-local-setup)
  to install the toolchain and enable the sandbox. The commands below build
  both executables. The [acceptance process](../docs/process.md) and proof
  checks are for authors. The optional independent evidence replay uses
  Git, jq and the standard Unix tools listed in [check-evidence.sh](check-evidence.sh).

Existing scripts can still build `lake --dir run build mitos-run` and call
`mitos-run graph` or `mitos-run providers`. Switch to `mitos scan` or
`mitos providers` with the same arguments. The reports, diagnostic prefix
and exit codes stay compatible. Changing executables can cause a result-cache
miss because snapshots include a digest of the executable.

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
mitos scan --repos "$d/repos.tsv" --out "$d/both" && mitos providers "$d/both/graph.json"
```

Read `web -> sdk` from consumer to provider. The requirement in web's
`go.mod` and the module declaration in sdk's `go.mod` share the path
`example.com/sdk`. The view gives both commits and zero-based UTF-8 byte
offsets plus lengths. The assumptions name the extractors behind the edge.
The CLI replaces characters outside printable ASCII with `?`. Use graph.json
for exact text. Check the two lines and replay the report's field spans against Git.

```sh
git -C "$d/web" grep -nF example.com/sdk HEAD -- go.mod
git -C "$d/sdk" grep -nF example.com/sdk HEAD -- go.mod
run/check-evidence.sh "$d/repos.tsv" "$d/both/clones" "$d/both/graph.json"
```

Drop sdk from the input. The web requirement now appears as
`Unresolved example.com/sdk`. The fixture also contains deliberately unreadable
paths and an unrelated toy requirement.

```sh
head -n 2 "$d/repos.tsv" > "$d/web.tsv"
mitos scan --repos "$d/web.tsv" --out "$d/one" && mitos providers "$d/one/graph.json"
```

## Query a saved report

Use the JSON from the two-repository scan. No query runs a new extraction.

```sh
mitos consumers example.com/sdk --report "$d/both/graph.json"
mitos explain web sdk --report "$d/both/graph.json"
```

- **Consumers** matches the exact provider identity key. The output lists
  distinct consumer repositories in sorted order and keeps every matching
  edge in report order. If several repositories provide the same kind and
  key, it flags the ambiguity and shows all matches. A declaration with
  zero consumers is different from a missing provider.
- **Explain** takes the consumer repository name first and the provider
  name second. It shows every recorded edge for that pair. Each edge
  distinguishes a direct match from one through a binding and lists
  the requirement, any intermediate facts, the provision and assumptions.
- **Scope** follows `providers`. Both endpoints must be in the designated
  files if the report lists pins. Otherwise the view spans all files.
  The header gives counts and coverage warnings for the whole scan.
  `consumers` shows unresolved references with the requested key.
  `explain` shows up to five unresolved references from the consumer
  and gives the total in scope. They have no assigned provider.
- **Interpretation** depends on the extractor. A `go-module` identity can
  come from a declaration in a manifest or an import in Go source.
  A workflow reference (`gha-uses`) and an environment read (`env`)
  describe source text. None proves what was built, run or deployed.
- **Exit status** is 0 for a displayed report, including missing or
  ambiguous providers, no matches and incomplete coverage. An unreadable
  file exits 1. Invalid arguments, malformed JSON and unsupported report
  versions exit 2. These queries trust the supplied report. Keep the scan
  status and check gaps before drawing conclusions from an empty answer.

## Verify a saved report

Use the same trusted inputs and plugin workspace as the scan. The report
supplies no Git URL, commit to fetch, executable or cache location. Both modes
need the scan prerequisites. They read pinned Git blobs and call the built-in
gate to digest the current plugins and select files. Each runs in a temporary
directory and leaves the saved report untouched.

```sh
mitos verify "$d/both/graph.json" --repos "$d/repos.tsv" --clones "$d/both/clones"
mitos verify "$d/both/graph.json" --repos "$d/repos.tsv" --clones "$d/both/clones" --rescan
```

- **Supplied observations** checks the reported marks against selected files in
  scan order. It rechecks mark limits, order and uniqueness, reads the text of
  each field from its UTF-8 byte span, and regenerates observations, keys, ids,
  edges, assumptions, unresolved requirements and designated pairs. Roles, scopes
  and exclusions come from the workspace's models, never the report. The entire
  report must match, including the plugin input digests, counts and skips.
  A consistent subset can pass. An author could delete a requirement, its
  edge and the corresponding counts or propose a different admissible mark.
- **Full rescan** independently extracts marks from every selected input
  with every plugin. Even duplicate contents go through separate
  per-file sandboxes. A requirement omitted from the saved report now causes
  a mismatch. This verifies the scan under the current extraction policies.
  Both modes display the remaining coverage gaps for policy skips such as
  oversized blobs or unreadable paths.
- **Types** come from each model's reviewed `types` declaration: the
  name, scope and fields of every observation the model can state, and how its key
  is made from the fields. Gate 6 proves that it covers them. A scan and a verification both
  read it from the plugin's worker with `mitos-gate extract types`, never from
  the report. Both stop when the types contradict each other. A scan refuses a file
  that has a mark of an undeclared type or shape, or two marks of one type at the same site,
  and a verification rejects a report that has one. A declaration gives the scope
  before the file's role narrows it, so an observation in a test file has scope
  `test` although no model declares that scope. Use `--rescan` to establish which
  marks the plugins actually emitted.

A plugin is its name and input digest in graph.json. A verifier accepts a report
only for the plugin digests it computes, so a report made before a plugin's
inputs changed needs a new scan.

Supply trusted `--pinned` and `--expect` inputs when verifying a designated
set of files and its expected pairs. `--pinned` takes a fetched fixture, such as
`eval/oracle/testdata/upstream/GoMod`, after `eval/oracle/trace/fetch-pins.sh`. The expected pairs are an external check and
are absent from graph.json. A private `--worker-cache` can reuse compiled
workers. Both modes refuse `--result-cache`, `--gate` and `--out`.
Use the [independent Git checker](check-evidence.sh) for a separate span
and chain check.

| Exit | Meaning |
|---|---|
| 0 | The named mode succeeded. The summary identifies its scope and any policy skips. |
| 1 | The report differs from the trusted inputs or reconstruction, or a file, reading, pin or expectation failed. Check the named mismatch, such as `edges, endpoints or evidence chains differ`. |
| 2 | Verification could not run to completion. Check arguments, report format, available Git objects, workspace and gate diagnostics. |

## How a scan runs

`mitos scan` runs every plugin in the workspace. It can start up to four concurrent
`mitos-gate extract run` calls for one plugin at a time. Use `--jobs 1` for serial
execution on a constrained host. The supported limits are 1, 2, 3 and 4. The choice
affects throughput and peak resource use. Each fresh extraction gets its own sandbox.

```sh
mitos scan --repos "$d/repos.tsv" --out "$d/serial" --jobs 1
cmp "$d/both/graph.json" "$d/serial/graph.json"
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
GoEnv reading. A fresh scan still asks the worker. A successful empty
reply records `read` with zero readings. A timeout records `ended` and
makes the scan exit 1. A missing reply or a gate refusal aborts the scan
with exit 2. Inferring success from the bytes would hide these failures.
The [GoEnv experiment](../eval/score/GoEnvBench.md) measures the cost of
those launches separately.

For a fixed set of inputs and worker outcomes, the order of files, marks and fact IDs
is the same at every job count. The scheduler divides each path list into contiguous
groups. It adds a gate call only when each group will contain at least 48 files.
The first split is at 96 files. Small scans still make one call per nonempty list.
Every call has a separate path list and shares the compiled worker cache. The runner
waits for all calls in the group before reporting a failure or cleaning up.

| Module | Responsibility |
|---|---|
| [Cli](MitosRun/Cli.lean) | Parse commands and write reports. |
| [Queries](MitosRun/Queries.lean) | Select consumers and explain evidence from a saved report. |
| [Verify](MitosRun/Verify.lean) | Reconstruct supplied claims or replay from trusted inputs and require a clean, exact report. |
| [Pipeline](MitosRun/Pipeline.lean) | Plan the scan, read pinned Git objects, gather results and check pins. |
| [Execution](MitosRun/Execution.lean) | Partition work, bound concurrency and restore input order. |
| [ResultCache](MitosRun/ResultCache.lean) | Reuse successful marks by file content and restore scan order. |
| [Extract](MitosRun/Extract.lean) | Call the gate and decode its protocol. |
| [WorkerResponse](MitosRun/WorkerResponse.lean) | Check the response against the requested files and classify failures. |
| [Graph](MitosRun/Graph.lean) | Admit readings, resolve identities and build evidence. |

## Repeat a scan

Use a private directory outside the repositories. The worker cache saves compiled
executables. The result cache saves one snapshot of successful marks per plugin.
Either flag works on its own. Omit the result cache to extract from scratch.

```sh
for pass in first second; do
  mitos scan --repos "$d/repos.tsv" --clones "$d/clones" --out "$d/$pass" \
    --worker-cache "$d/workers" --result-cache "$d/results" --jobs 4
done
cmp "$d/first/graph.json" "$d/second/graph.json"
cmp "$d/first/graph.md" "$d/second/graph.md"
```

With `--result-cache`, the runner streams the selected bytes to Python 3.8+
(`-I -S`, standard library `hashlib`) for SHA-256 before staging. An all-hit
scan needs no worker input files. If the helper is unavailable, the runner stages
the inputs and uses `sha256sum`. Both paths check the current bytes.

Stderr reports the number of inputs served from the snapshot, fresh inputs
before sharing, duplicate calls avoided and the total number of staged files. Every scan
selects paths through the gate, checks each plugin's inputs digest, reads pinned blobs and
rebuilds the graph. A worker sees only file contents. Identical bytes can reuse marks
even after a rename. The current repository, commit and path always come from Git, and the
role from the model.
The runner rechecks mark order, uniqueness and spans against the current input.
Empty successes can hit. Failed workers and refused readings have to run again.

The snapshot matches the SHA-256 digests of the input bytes, plugin inputs,
runner and gate. A changed plugin, model or binary invalidates that plugin’s snapshot.
A missing or damaged snapshot falls back to extraction. A refresh replaces the
snapshot with successful results from the current scan. The cache stays bounded
to one snapshot per plugin. Concurrent writers can cause misses.

**Trust the cache directory as you would the local build.** Checksums detect
accidental corruption. Anyone who can replace both files can forge a result.
Keep it private, avoid caches supplied by a repository or an untrusted CI job,
and omit `--result-cache` for an independent replay. The runner rejects combining
it with a custom `--gate`. The on-disk data under `mitos-results-v2/` contains
digests and mark metadata, including source positions.

## Read the real sample by provider

If you followed the [quickstart](../README.md#scan-repositories), reuse
the saved report. Only the optional source check needs the clones.

```sh
report=results/graph.json
clones=results/clones
```

To produce a fresh sample instead, run these commands from the Mitos
root after building the CLI and gate.

```sh
d=$(mktemp -d)
eval/oracle/trace/fetch-pins.sh "$PWD/eval/oracle/testdata/upstream/GoMod"
mitos scan --repos run/repos.tsv --out "$d/sample" \
  --pinned eval/oracle/testdata/upstream/GoMod --expect run/pinned-pairs.tsv
report="$d/sample/graph.json"
clones="$d/sample/clones"
```

### From a repository name to a module path

Suppose you know the repository as `grpc`. In the offline listing, find
`Provider grpc` and read the first edge beneath it. Here `grep` narrows
the long listing to those two lines.

```sh
mitos providers "$report" | grep -A1 '^Provider grpc '
```

```text
Provider grpc | consumers (6): argo-cd, etcd, gh-cli, kubernetes, prometheus, traefik
  argo-cd -> grpc  google.golang.org/grpc
```

The **last field** on the arrow line is the key for `consumers`.
The **two names** on that line are the arguments for `explain`, in order.

```sh
mitos consumers google.golang.org/grpc --report "$report"
mitos explain argo-cd grpc --report "$report"
```

Check for `13 designated files` in the query header. Both endpoints
must be in those manifests. The six consumers above count once each,
even with multiple declarations. The [20 expected pairs](pinned-pairs.tsv)
concern this view. The full graph also includes other files.

| If you see this in the sample | What to check |
|---|---|
| `No provider recorded in this view.` for `consumers grpc` | Use the full module path. A repository name can differ from its key. |
| `No matching edge recorded in this view.` for `explain grpc argo-cd` | This asks the reverse question. Put the consumer first. |
| `Incomplete coverage.` | Check the scan exit status and the skipped paths. Both empty answers above can exit 0. |

### What the match establishes

In `explain`, both `requires` and `provides` say `Go module declaration`.
The GoMod extractor assigns the `runtime` scope to these facts. The
`confirmed` status describes the match in the graph. Establishing use
in a deployed binary requires separate evidence, such as build metadata.

The saved report gives the commits, paths and byte spans. To check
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
files at two paths therefore keep separate facts, each with its own role.
`classify` runs in the plugin's worker, so a class is as trustworthy as that
worker is. A report never supplies one.

| Class | Go files (`GoImport`, `GoEnv`) | Effect on a fact |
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
of a declaring type from source files. It is a definition for later queries. Edge
resolution does not use it and matches declarations whatever their role or scope.
Today only `GoMod` declares any.

The exclusions apply first, then a `_test.go` name, then the example folders, the
test folders and the generated names. So `examples/test/x.go` is an example and
`test/x.pb.go` is a test. The rules are in
[`Models/GoFiles.lean`](../examples/acme/Models/GoFiles.lean) and look at names
only. A test helper outside `_test.go` and the test folders, or generated code under
another name, counts as source. A production package under a test folder counts as
test. A package that Go builds only when it is named directly, such as one
under `testdata`, is still left out. The policy makes no exception for standard library imports.
`GoMod` treats every `go.mod` as source, even under `testdata`, since the Go
command finds a module by that file name alone (#332). `GhaUses` and
`ToyRequire` also have only source files.

[`Models/LeanFiles.lean`](../examples/acme/Models/LeanFiles.lean) holds the same kind of policy for
Lean files, which `LeanImport` uses. It reads a copy under `vendor/` as
`vendored-source` and a cheat case, a mutant or a file under `testdata/` as `fixture`.

`excluded` in graph.json names the plugin, repository, path and reason.
An exclusion follows the reviewed policy, so it does not make coverage
incomplete. `skipped` still lists the gaps, such as links and oversized blobs.

## The report format

graph.json is version 4. The tools refuse every other version. Scan again to
replace an older report.

| Part | What it holds |
|---|---|
| `plugins` | Each plugin's inputs digest and the types its model declares |
| `observations` | Each occurrence: its type, its named fields with byte span and text, its key, role, scope and origin |
| `rules` | The rules that the edges come from, each with the types that its steps take |
| `edges`, `unresolved` | The answers. An edge holds its rule and the ids of its observations, from the requirement to the provider |

The rules are `Mitos.Rules.Go.table` in the core. An import joins only a module with exactly
its path. An edge has no copy of its observations, so the tools read its chain from the ids,
and refuse a report with an edge that its observations do not show.

An observation that no rule takes and that is not unresolved counts as incomplete coverage:
graph.md gives the number as `unused`, and the viewers and `verify` print it as
`outside the rules`. A new model needs a rule in the table to join the graph.
No rule takes `lean.import`: an import joins a file only through the Lake context that
builds it (#1390). None takes `lean.header` either, so each Lean file read adds to the count.
No rule takes `go.replace`: the resolver does not apply a `replace`, so an edge through
a replaced module can name the wrong provider, and the count says that such lines exist.

## When a provider is missing

Read the full-scan counts first. A skipped path never reached a worker.
A worker failure, refused file or refused reading leaves a gap. Inspect
`skipped`, `notUtf8Paths`, `files[].ends` and `refused` in graph.json.
Inspect `observations` too. One with `gap: true` is a form that its model
recognizes but does not resolve. One that no rule takes
and that is not unresolved is listed as `Outside the rules`.
Unresolved requirements were admitted but lack a match in the graph.
Only a view with no edges, unresolved requirements or reported gaps says
`No matches`. Without pins the view covers all files.

Keep the original scan exit status. Skips and unresolved requirements can
occur even on exit 0. Exit 1 writes a report but signals a failure, including
a possible `--expect` difference. Exit 2 aborts the scan. The viewer reads
the report as supplied and cannot recheck expectations or authenticate it.
The viewer exits 0 after displaying a valid report, 1 for a missing file
and 2 for malformed JSON.
