# Measuring plugin acceptance

For the separate advisory `/bench` workflow, see [Requesting a sample benchmark](../../docs/bench.md).

See the [one-runner experiment](AcceptanceOne.md) to time a single queue with the existing
Lake commands or a prebuilt gate. It runs locally and produces no admission evidence.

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

### Serial control and recovery

Pushes to main and manual [CI runs](../../.github/workflows/ci.yml) retain
the serial lane. Use it to investigate discrepancies. A serial success
cannot stand in for the required PR manifest. To return PRs to serial
acceptance, use the [source patch](../../.github/scripts/serial-acceptance.patch)
below with owner review.

Start on a clean branch from current main. Stop on any error. Review the
staged change before committing it for a fresh PR and full CI run.

```sh
patch=.github/scripts/serial-acceptance.patch
git apply --index --check "$patch"
git apply --index "$patch"
git diff --cached
```

Run these checks after applying the patch and again after restoring the
parallel route.

```sh
.github/scripts/ci-select.test.sh
python3 -I .github/scripts/ci-select-mutants.test.py
.github/scripts/ci-lane.test.sh
lake build mitos-gate mitos-test MitosGateSuites BenchSuites PRSuites
python3 -I .github/scripts/prove.test.py
lake test -- --jobs 1 --suite CiSelect --suite WorkflowCiShape --suite WorkflowEvidence --suite AcceptanceEvidence
```

Inspect the build job's **select** output for a change that requires
acceptance. During recovery expect only `accept` for that family. It lints
and judges all plugins with the existing serial checks. Any failure blocks
`prove` and therefore `gate`. The `--lanes` and `--pr-lanes` commands always
list the serial and parallel inventories respectively. The selector chooses
which inventory to use.

To restore the parallel route, apply the reverse edit on a clean branch with
the recovery commit, then repeat review and full CI.

```sh
git apply --index --reverse --check .github/scripts/serial-acceptance.patch
git apply --index --reverse .github/scripts/serial-acceptance.patch
```

Expect all configured `accept-*` workers again. The [rehearsal](../../.github/scripts/prove.test.py) applies
and reverses the patch in a disposable repository. It simulates failed
checks and uses the compiled evidence planner and checker. The
[evidence suite](../../gate-test/MitosGateTest/Suite/AcceptanceEvidence.lean)
also exercises a failed child, a changed record and stale or missing evidence.

## Manual timing trial

Dispatch **Acceptance timing trial** for the paired controls in
[#1248](https://github.com/kitimark/mitos/issues/1248). The measurements
are advisory. CI never consumes the trial's artifacts.

For each arm use a clean, private checkout of the same revision, Linux sandbox
support and a separate writable build tree. The workflow runs two repetitions
on fresh hosted runners. Each starts from the usual main cache when available.
For one arm locally, set `arm` to `serial`, `left` or `right` and run

```sh
export LAKE_NO_CACHE=1
lake build mitos-gate MitosGate.AcceptanceEvidence
/usr/bin/time -v lake env lean -DwarningAsError=true --run tools/Bench/Acceptance.lean "$arm"
```

The program discovers all names from the gate and lints **all** of them before
judging the selected ones. A common per-plugin command makes timings comparable.
It repeats Lake startup for each plugin, so compare with
the paired serial control. The first plugin can pay shared build costs on each
runner. Seven earlier serial runs suggested trying GhaUses and ToyRequire
together, with all remaining names on the other runner.

For each repetition, use the job logs and GitHub start and finish times.

1. Require exactly one successful job for each arm. Check the same run, attempt,
   pair, commit, tree, cache source and full inventory. Reject an
   incomplete or ambiguous log. Each selected plugin must have one successful
   gate run with the same verdict as serial. No result is reusable by a different run.
2. Report plugin and lint times. For the serial control, subtract lint and
   plugin times from `accept-trial total` to estimate other command overhead.
   On each parallel worker the plugin times overlap. Use its measured total.
   Logs print in inventory order after the children finish, so their print
   times cannot recover start times. Job duration also includes setup and build.
   Parallel elapsed time spans the earlier start to the later finish. Total
   runner time is the sum of both job durations. Report medians and ranges.
3. Record maximum resident set size from GNU time per arm in KiB. This is a
   process peak, not simultaneous memory across two machines. Discard failed
   pairs and report the reason. Report queue skew and cache differences.

In [six paired trials](https://github.com/kitimark/mitos/pull/1273), all
five paranoid judgments and records agreed with serial execution. Median
elapsed time was 18m26s serial (15m35s–23m18s) and 11m23s parallel
(8m27s–13m50s). The median paired change in runner time was +6.6%
(−11.1% to +44.7%). These measurements predate concurrency **within**
each worker. A [later trial](https://github.com/kitimark/mitos/issues/1248#issuecomment-7886036771)
found no reliable benefit from swapping GoImport and ToyRequire. Compare
time through `gate` separately since another lane can finish last.

## Checking trial evidence

Each measurement job uploads its raw gate stdout for whole-inventory lint
and for each selected plugin, plus a manifest. A seventh job reads the
artifacts from this run in separate directories. It builds the gate on a
clean checkout, obtains the plugin list again, and computes the expected
manifest for each arm. This binds each output to the run, attempt, pair,
arm, commit, Git tree, inventory and the SHA-256 of each log. The only variable field allowed when comparing validated gate
output with its serial control is the built-check duration in milliseconds.
The raw digest still covers that field.

A failed job, a stale attempt, any missing or extra partition, an unexpected
file or a changed verdict invalidates the comparison. Logs and manifests must
be regular UTF-8 files no larger than 1 MiB each. If retrying, rerun **all**
jobs together. To reproduce the checks locally run

```sh
lake test -- --jobs 1 --suite AcceptanceEvidence --suite WorkflowNoCache
```

The workflow passes its job result and revision through the Actions context.
Both workflows check consistency within a run. A manifest cannot authenticate
a producer that controls both a log and its digest. CI still relies on the
workflow, gate and hosted jobs. Changes to admission need owner review.

## Correctness tests

Run `lake test -- --suite BenchTest.Suite.Trial` from the repository root. This
uses the built gate and the real verification command on a temporary checkout.
Two synthetic pairs vary elapsed time. One control gives a faster worker a
different result and a matching manifest. The command must reject it. No GitHub
access, credentials, live acceptance run or timing threshold is involved.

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
(cd run && lake build mitos-run)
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
`--profile full` runs one first-scan pair over 13 repositories with
the pinned GoMod corpus and expected pairs, followed by the same cache
exercise. Both profiles use all five plugins and four jobs.
Budget up to ten minutes per sample scan, two hours per full scan,
30 minutes per build invocation and ten minutes per repository fetch.

Follow `observations.json` during the experiment. Only a completed
command writes `comparison.json`. The schema `mitos-bench/1` records
the harness, plan, compiler, input hashes, worker cache keys, machine,
load, preparation time, subprocess statuses, resource usage and ordered
scan rows. Wall time uses a monotonic clock. CPU combines child user
and system time. Peak memory is the largest per-process RSS in KiB
reported by Linux wait4, including descendants. Each row gives the
runner's phases, report hashes and counts. File launches are inferred
from file rows minus reported cache hits and within-plugin duplicate
sharing. Phase timings can overlap and exclude sandbox startup.

The Lean decision requires the exact order and number of successful
scans. Both report hashes must be the same on every scan of both arms.
This covers all ordered facts, identities, spans, unresolved rows,
skips, failures and edges. The numbers of files, facts, edges,
unresolved rows, skips and failures must match the counts pinned in
`Bench.Compare.reference`. No report hash is pinned, because a report
holds each plugin's inputs digest and any model edit changes it. A
wrong result that both revisions give alike, with the reference
counts, is therefore not detected here. The gate's own checks and the
paired and pinned corpora cover correctness.

The full counts follow the [file role policy](../../run/README.md#file-roles-and-exclusions).
A separate script, with its own copy of the policy, projected them from the reports of
`d7f125b` and the pinned Git trees before the first scan with roles (#1315). A
commit from before the policy has other full counts and another report version, so
it cannot be an arm either. The same holds for a commit from before version 3 of
graph.json (#1316), whose report has no `observations`.

Before fetching repositories or building workers, the observer checks
both exported workspaces against the names in `Bench.Compare.plugins`.
After a change to the plugins or to what they extract, check fresh
sample and full reports independently, then update the names, the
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
lake test -- --suite BenchTest.Suite.Compare --suite BenchTest.Suite.Usage
```

The usage module processes normalized call rows independently. Journal
discovery and provider-specific processing remain local. The existing
Python helper continues to serve its callers.
