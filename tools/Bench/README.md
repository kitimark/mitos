# Measuring plugin acceptance

For the separate advisory `/bench` workflow, see [Requesting a sample benchmark](../../docs/bench.md).

## Required PR checks

Set `accept_shards` and `accept_jobs` in
[`ci-lane.sh`](../../.github/scripts/ci-lane.sh). These are the only two settings
for PR acceptance. Start with one shard and five jobs. For two runners with
at most two simultaneous judgments each, use `accept_shards=2` and
`accept_jobs=2`. Both counts must be positive. Each shard must have work,
so the shard count cannot exceed the number of plugins.

The selector generates `accept-0` through `accept-(n-1)`. Each worker discovers
the same ordered plugin inventory with `accept --all --list`, lints all plugins,
then judges the plugins at zero-based indices congruent to its shard index
modulo the shard count. Each judgment uses the prebuilt paranoid gate and a
fresh build directory. The gate writes nothing in the checkout. The worker
checks the checkout against Git before and after the batch.

The planner requires the full configured group whenever acceptance is selected.
After a successful matrix, `prove` requires one artifact per configured worker
and rejects any extra artifact. It computes the partition again from its own
checkout and checks exact files, digests, gate transcripts,
case order and key counts after triage. Each slot 0 manifest binds the shard
index and count, the plugin inventory, revision, tree, run and build attempt.
The job limit controls scheduling only. A failed shard can be retried with
the successful shards from that build. After a new build or expired artifacts,
rerun all jobs.

To exercise two shards locally on Linux with Bubblewrap, start in a clean
checkout with the pinned toolchain and use a fresh directory.

```sh
set -eu
export LAKE_NO_CACHE=1 GITHUB_RUN_ID=1 MITOS_BUILD_ATTEMPT=1
export GITHUB_SHA=$(git rev-parse HEAD)
lake build mitos-gate
gate=.lake/build/bin/mitos-gate
out=$(mktemp -d)
for k in 0 1; do
  "$gate" accept-ci run --shard "$k/2" --jobs 2 "$out/accept-$k"
done
"$gate" accept-ci verify --shards 2 success "$out"
```

### Serial control

Pushes to main and manual [CI runs](../../.github/workflows/ci.yml) retain
the serial lane. Use it to investigate discrepancies. A serial success
cannot stand in for the required PR manifest.

The [evidence suite](../../gate-test/MitosGateTest/Suite/AcceptanceEvidence.lean)
exercises a failed child, a changed record and stale or missing evidence.
A manifest cannot authenticate a producer that controls both a log and its
digest. CI still relies on the workflow, gate and hosted jobs. Changes to
admission need owner review.

## Benchmark suites

Add a benchmark suite as a direct child of `tools/BenchTest/Suite/` with one
`@[mitos_suite]` declaration. The Lean driver sorts gate, benchmark and PR suite paths
together before assigning shards. Each file has its own digest, result and log.
The gate checks all three directories against Git independently before verifying
those records. Changes under `tools/` select all lanes. Timing remains advisory.

## Comparing first scans locally

Start in a clean, trusted Mitos checkout with both commits available as
Git objects. Use an ordinary account on Linux with Python 3.10+, Git,
Bubblewrap, user namespaces, the pinned Lean toolchain and the normal
gate build prerequisites. Use a private machine or disposable runner
with space for two fresh builds, their caches and the pinned sources.
The command never needs a GitHub token, model credentials or journals.
Build the executable and dependencies in this trusted checkout.

```sh
lake build mitos-gate mitos-bench
(cd run && lake build mitos)
.lake/build/bin/mitos-bench compare --base "$BASE_SHA" --head "$HEAD_SHA" --profile sample --out comparison
```

Use two complete lowercase commit IDs. Passing the same commit twice
gives an identical-build control. Use a new output directory each time.
The trusted operator chooses the harness revision and both inputs.
Never start the command from the candidate's checkout.

The harness exports ordinary Git blobs for the two gates and runners.
It takes the Lake configuration, plugins, models, core,
toolchain and repository lists from the trusted checkout. Both commits
must agree with the pinned core, workspace, manifests and workload.
Changes outside the gate and runner sources are not measured. The
command fetches the public pinned sources with Git. For offline use set
`MITOS_BENCH_MIRROR` to a trusted directory containing one bare
`<name>.git` per row of [run/repos.tsv](../../run/repos.tsv). Each
fresh fetch still requests the pinned commit.

Each arm builds in its own networkless Bubblewrap sandbox with fresh
build directories, a read-only source tree and read-only prebuilt public
package dependencies. Use a clean dependency store without private data.
The launcher passes an empty environment except for fixed local paths
and build settings. In both private exports, the gate, core and runner
use the same 64 MiB Lean thread stacks as the acceptance builds. This
keeps dedicated compiler threads within the 16 GiB address-space limit.
Each arm compiles its workers through the regular gate. Measured scans
mount those workers, the binaries and input clones read-only. The normal digest checks, plugin selection and per-file
sandboxes stay in place. The benchmark has no role in acceptance or merge
decisions and cannot write back to the checkout.

### Reading a comparison

The [sample](Sample.md) runs five first-scan pairs, starting with base
then alternating the order. Each first scan has no result cache. Each
arm then runs once to populate a private cache and once more warm.
`--profile full` runs one first-scan pair over the 13 pinned
repositories, followed by the same cache exercise. After each scan, outside
its measured time, the arm prints its answers with `mitos graph`. Both profiles use all twelve plugins and four jobs.
Budget up to ten minutes per sample scan, two hours per full scan,
30 minutes per build invocation and ten minutes per repository fetch.

Follow `observations.json` during the experiment. Only a completed
command writes `comparison.json`. The schema `mitos-bench/1` records
the harness, plan, compiler, input hashes, worker cache keys, machine,
load, preparation time, subprocess statuses, resource usage and ordered
scan rows. Wall time uses a monotonic clock. CPU combines child user
and system time. Peak memory is the largest per-process RSS in KiB
reported by Linux wait4, including descendants. Each row gives the
runner's phases, the counts, and the hashes of the snapshot and of the answers. File launches are inferred
from file rows minus reported cache hits and within-plugin duplicate
sharing. Phase timings can overlap and exclude sandbox startup.

The Lean decision requires the exact order and number of successful
scans. Both hashes must be the same on every scan of both arms. The
snapshot covers all ordered facts, spans, types, skips and failures, and
the answers cover each edge with its evidence and each unresolved row. The numbers of files, facts, edges,
unresolved rows, skips and failures must match the counts pinned in
`Bench.Compare.reference`. No hash is pinned, because a snapshot
holds each plugin's inputs digest and any model edit changes it. A
wrong result that both revisions give alike, with the reference
counts, is therefore not detected here. The gate's own checks and the
paired and pinned corpora cover correctness.

The full counts follow the [file role policy](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/run/README.md#file-roles-and-exclusions).
A separate script, with its own copy of the policy, projected them from the reports of
`d7f125b` and the pinned Git trees before the first scan with roles (#1315).
The 359 `replace` lines in the `go.mod` files of those trees joined the facts
with `go.replace` (#1461), and `go mod edit -json` counts as many. `GoGrpcStub` and `ProtoRpc`
(#1364) added 366 files, 213 `.pb.go` and 153 `.proto`, two skips of `.pb.go` files above 1 MiB and
695 facts. A second projection from the same trees gives the files and the skips. A reader on
`go/parser` counts 331 client methods and 74 services, a text search 288 `rpc`s, and the two methods
of traefik's 2017 stub are gaps. `GoGrpcClient` and `GoGrpcServer` (#1364) each read the 23,531 `.go`
files that `GoImport` reads and that are not `.pb.go`, with 23,178 different contents, and skip 13. They add
18,516 facts. A checker on `go/ast` finds the same 15,769 methods, 230 registration calls and 82 raw calls, and it finds
one method more, with type parameters of its own, which the model does not read. `DeployBinding`
(#1365) reads 2,168 `.yaml` and `.yml` files with 2,099 different contents, and skips 14, four links
and ten files above 1 MiB. They add 6 facts, one gap for each file that holds both `environment` and
`workload` as words. A text search finds the same six files. `GoGrpcConn` (#1365) reads the files of
`GoGrpcClient` and adds 1,560 facts: 795 `go.main` and 765 `grpc.connection-gap`. A checker on `go/ast`
finds as many of each at the same places, and no call that dials the value of an environment variable. A
commit from before the policy has other full counts, so
it cannot be an arm either. The same holds for a commit whose scans wrote
graph.json, from before the switch to snapshots (#1313).

Before fetching repositories or building workers, the observer checks
both exported workspaces against the names in `Bench.Compare.plugins`.
After a change to the plugins or to what they extract, check fresh
sample and full scans independently, then update the names, the
counts and [sample provenance](Sample.md) together. Never derive the
counts from a candidate's output. Both commits need a gate with
`extract digest`, so a commit from before it cannot be an arm.

The summary reports fresh pairs in base/head order, medians and ranges
in milliseconds. Only uniformly faster, replicated pairs between
distinct commits with different gate or runner Lean sources can show
a repeatable gain. The fingerprint covers the exported Lean paths and
bytes in Git tree order, so even a comment can change it. One full pair always
leaves speedup inconclusive. A bad comparison exits nonzero. A crash,
timeout or interruption can leave partial observations without a verdict.
Timing remains advisory. A producer can fabricate logs or replay known
answers. These local files neither authenticate a producer nor replace
the required verification checks.

Run the offline checks with

```sh
lake test -- --suite BenchTest.Suite.Compare
```
