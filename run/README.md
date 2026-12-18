# Who depends on this repository?

Run from the Mitos root after [local setup](../docs/process.md#4-local-setup).
Use Linux with Git, jq and working unprivileged bubblewrap. If you already have
a graph report, just build `mitos-run` and run `mitos-run providers PATH/graph.json`.

## Local example

Build once and make two local Git repositories using the runner's fixtures.

```sh
lake build mitos-gate
lake --dir run build mitos-run
export PATH="$PWD/run/.lake/build/bin:$PATH"
d=$(mktemp -d)
head -n 1 run/repos.tsv > "$d/repos.tsv"
run/RunTest/mkfixtures.sh "$d" |
  awk -v d="$d" '$1=="web" || $1=="sdk" {print $1 "\tfile://" d "/" $1 "\t" $2 "\tMIT"}' >> "$d/repos.tsv"
```

Scan and read the result with one command. Each scan needs a new output directory.

```sh
mitos-run graph --repos "$d/repos.tsv" --out "$d/both" && mitos-run providers "$d/both/graph.json"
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
mitos-run graph --repos "$d/web.tsv" --out "$d/one" && mitos-run providers "$d/one/graph.json"
```

## How a scan runs

`mitos-run graph` runs every accepted plugin. It can start up to four concurrent
`mitos-gate extract run` calls for one plugin at a time. Use `--jobs 1` for serial
execution on a constrained host. The supported limits are 1, 2, 3 and 4. The choice
affects throughput and peak resource use. Each fresh extraction gets its own sandbox.

```sh
mitos-run graph --repos "$d/repos.tsv" --out "$d/serial" --jobs 1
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
  mitos-run graph --repos "$d/repos.tsv" --clones "$d/clones" --out "$d/$pass" \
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
mitos-run graph --repos run/repos.tsv --out "$d/sample" \
  --pinned examples/acme/Models/GoMod/Corpus --expect run/pinned-pairs.tsv
mitos-run providers "$d/sample/graph.json" | less
```

Search for `Provider grpc`. The view groups edges whose **two endpoints**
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
