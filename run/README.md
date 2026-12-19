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
  the accepted plugin workspace available. The gate checks acceptance records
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
for exact text. Check the two lines and replay the report's fact spans against Git.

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

Use the same trusted inputs and accepted workspace as the scan. The report
supplies no Git URL, commit to fetch, executable or cache location. Both modes
need the scan prerequisites. They read pinned Git blobs and call the built-in
gate to check current records and select files. Each runs in a temporary
directory and leaves the saved report untouched.

```sh
mitos verify "$d/both/graph.json" --repos "$d/repos.tsv" --clones "$d/both/clones"
mitos verify "$d/both/graph.json" --repos "$d/repos.tsv" --clones "$d/both/clones" --rescan
```

- **Supplied facts** checks the reported marks against selected files in
  scan order. It rechecks mark limits, order and uniqueness, reads keys from
  their UTF-8 byte spans, and regenerates facts, ids, endpoints, chains,
  assumptions, unresolved requirements and designated pairs. The entire
  report must match, including the plugin record digests, counts and skips.
  A consistent subset can pass. An author could delete a requirement, its
  edge and the corresponding counts or propose a different admissible mark.
- **Full rescan** independently extracts marks from every selected input
  with every accepted plugin. Even duplicate contents go through separate
  per-file sandboxes. A requirement omitted from the saved report now causes
  a mismatch. This verifies the scan under the current extraction policies.
  Both modes display the remaining coverage gaps for policy skips such as
  oversized blobs or unreadable paths.
- **Kinds** follow the current [v1 combinations](MitosRun/Verify.lean) of
  extractor, identity, role and scope. A new combination requires review.
  This compatibility check can move to model declarations once
  [#1118](https://github.com/kitimark/mitos/issues/1118) lands. Use
  `--rescan` to establish which marks the plugins actually emitted.

Supply trusted `--pinned` and `--expect` inputs when verifying a designated
corpus and its expected pairs. The expected pairs are an external check and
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

`mitos scan` runs every accepted plugin. It can start up to four concurrent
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
selects paths through the gate, checks acceptance records, reads pinned blobs and
rebuilds the graph. A worker sees only file contents. Identical bytes can reuse marks
even after a rename. The current repository, commit and path always come from Git.
The runner rechecks mark order, uniqueness and spans against the current input.
Empty successes can hit. Failed workers and refused readings have to run again.

The snapshot matches the SHA-256 digests of the input bytes, acceptance record,
runner and gate. A changed record or binary invalidates that plugin’s snapshot.
A missing or damaged snapshot falls back to extraction. A refresh replaces the
snapshot with successful results from the current scan. The cache stays bounded
to one snapshot per plugin. Concurrent writers can cause misses.

**Trust the cache directory as you would the local build.** Checksums detect
accidental corruption. Anyone who can replace both files can forge a result.
Keep it private, avoid caches supplied by a repository or an untrusted CI job,
and omit `--result-cache` for an independent replay. The runner rejects combining
it with a custom `--gate`. The on-disk data under `mitos-results-v1/` contains
digests and mark metadata, including source positions.

## Read the real sample by provider

Use a saved report from this command or fetch the 13 repositories yourself.
Set `d=$(mktemp -d)` if you skipped the local example.

```sh
mitos scan --repos run/repos.tsv --out "$d/sample" \
  --pinned examples/acme/Models/GoMod/Corpus --expect run/pinned-pairs.tsv
mitos consumers google.golang.org/grpc --report "$d/sample/graph.json"
mitos explain argo-cd grpc --report "$d/sample/graph.json"
mitos providers "$d/sample/graph.json" | less
```

The first command lists six consumers. In the second, read
`argo-cd -> grpc` as a declaration match. The identity is
`[go-module] google.golang.org/grpc` on both sides. Check the byte
offsets in the two pinned `go.mod` files and the coverage warning
before using this as evidence of a relationship.

In the full provider listing, search for `Provider grpc`. The view groups edges whose **two endpoints**
are in the designated manifests. The 20 distinct pairs in
[the expected subset](pinned-pairs.tsv) exclude other files in the full graph.
Each consumer counts once per provider, even with multiple declarations.
The six consumers of grpc are argo-cd, etcd, gh-cli, kubernetes, prometheus and traefik.

Verify both source lines against the commits printed in the view.

```sh
git -C "$d/sample/clones/argo-cd.git" grep -nF 'google.golang.org/grpc ' 94037c4d4e1af4bd0651d37a179fbd9e347e668c -- go.mod
git -C "$d/sample/clones/grpc.git" grep -nF 'module google.golang.org/grpc' c9ab42cdb0a2b3e7b9d5510ebbc999638ee41eb7 -- go.mod
git ls-remote https://github.com/grpc/grpc-go refs/tags/v1.85.0
```

[Argo CD line 119](https://github.com/argoproj/argo-cd/blob/94037c4d4e1af4bd0651d37a179fbd9e347e668c/go.mod#L119)
requests v1.84.0. [gRPC line 1](https://github.com/grpc/grpc-go/blob/c9ab42cdb0a2b3e7b9d5510ebbc999638ee41eb7/go.mod#L1)
declares the module path. The tag ties the sampled commit to v1.85.0.
This edge records a module path match. Establishing a deployed version
requires separate evidence such as build metadata from the deployed binary.

## When a provider is missing

Read the full-scan counts first. A skipped path never reached a worker.
A worker failure, refused file or refused reading leaves a gap. Inspect
`skipped`, `notUtf8Paths`, `files[].ends` and `refused` in graph.json.
Unresolved requirements were admitted but lack a match in the graph.
Only a view with no edges, unresolved requirements or reported gaps says
`No matches`. Without pins the view covers all files.

Keep the original scan exit status. Skips and unresolved requirements can
occur even on exit 0. Exit 1 writes a report but signals a failure, including
a possible `--expect` difference. Exit 2 aborts the scan. The viewer reads
the report as supplied and cannot recheck expectations or authenticate it.
The viewer exits 0 after displaying a valid report, 1 for a missing file
and 2 for malformed JSON.
