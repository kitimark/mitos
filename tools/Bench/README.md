# Measuring plugin acceptance

For the separate advisory `/bench` workflow, see [Requesting a sample benchmark](../../docs/bench.md).

See the [one-runner experiment](AcceptanceOne.md) to time a single queue with the existing
Lake commands or a prebuilt gate. It runs locally and produces no admission evidence.

## Required PR checks

Whenever pull request CI selects acceptance, it schedules two separate
hosted runners, `accept-0` and `accept-1`. Each starts from the same build,
discovers the inventory again and runs whole-inventory lint before judging
its assigned records. One takes GhaUses and ToyRequire, the other takes all
remaining names. Each runner executes up to two record commands at once,
each with a private writable copy of the accepted records. Every plugin
goes through the paranoid gate and Git record check. The gates, sandbox
limits and per-file workers stay unchanged. Both partitions must be nonempty
and together cover every plugin exactly once. The selector falls back to the
full PR inventory on invalid output.

`prove` requires a successful matrix and both acceptance artifacts. It
reconstructs the inventory and model lock from its own checkout and checks
the exact files, digests, gate transcripts, case order and key counts after
triage. Each manifest binds both workers' record inputs, the revision and
tree, workflow run and producing build attempt. Retrying a failed worker
can reuse a successful sibling from that same build. After a new build or
expired artifacts, rerun all jobs. An invalid receipt fails the gate.

### Serial control and recovery

Pushes to main and manual [CI runs](../../.github/workflows/ci.yml) retain
the serial lane. Use it to investigate discrepancies. A serial success
cannot stand in for either required PR worker. Both recovery options need
owner review.

* For concurrency within workers, restore sequential collection as it ran
  before [#1299](https://github.com/kitimark/mitos/pull/1299). Keep both
  partitions, their verification and the checks for failed children and
  changed records.
* To return PRs to one serial lane, apply the
  [source patch](../../.github/scripts/serial-acceptance.patch) below.
  Reversing [#1273](https://github.com/kitimark/mitos/pull/1273) alone
  conflicts with later changes.

Start on a clean branch from current main. Stop on any error. Review the
staged change before committing it for a fresh PR and full CI run.

```sh
patch=.github/scripts/serial-acceptance.patch
git apply --index --check "$patch"
git apply --index "$patch"
git diff --cached
```

Run these checks after applying the patch and again after restoring the
split route.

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
and judges all records with the existing serial checks. Any failure blocks
`prove` and therefore `gate`. The `--lanes` and `--pr-lanes` commands always
list the serial and split inventories respectively. The selector chooses
which inventory to use.

To restore the split route, apply the reverse edit on a clean branch with
the recovery commit, then repeat review and full CI.

```sh
git apply --index --reverse --check .github/scripts/serial-acceptance.patch
git apply --index --reverse .github/scripts/serial-acceptance.patch
```

Expect both `accept-0` and `accept-1` again. Each must supply evidence from
the same build. The [rehearsal](../../.github/scripts/prove.test.py) applies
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
It repeats Lake startup and the record checks for each plugin, so compare with
the paired serial control. The first plugin can pay shared build costs on each
runner. Seven earlier serial runs suggested trying GhaUses and ToyRequire
together, with all remaining names on the other runner.

For each repetition, use the job logs and GitHub start and finish times.

1. Require exactly one successful job for each arm. Check the same run, attempt,
   pair, commit, tree, cache source, model lock and full inventory. Reject an
   incomplete or ambiguous log. Each selected plugin must have one successful
   gate run with the same verdict and record digest as serial. The gate checks
   regenerated records against Git. No result is reusable by a different run.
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
arm, commit, Git tree, model lock, every committed record and the SHA-256
of each log. The only variable field allowed when comparing validated gate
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
It takes the Lake configuration, accepted records, locked models, core,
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
mount those workers, the binaries and input clones read-only. The normal record checks, plugin selection and per-file
sandboxes stay in place. The benchmark has no role in acceptance or merge
decisions and cannot write back to the checkout or publish a record.

### Reading a comparison

The [sample](Sample.md) runs five first-scan pairs, starting with base
then alternating the order. Each first scan has no result cache. Each
arm then runs once to populate a private cache and once more warm.
`--profile full` runs one first-scan pair over 13 repositories with
the pinned GoMod corpus and expected pairs, followed by the same cache
exercise. Both profiles use all five accepted plugins and four jobs.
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
scans. Both report hashes must match the trusted reference on every
scan. This covers all ordered facts, identities, spans, unresolved
rows, skips, failures and edges. The full v1 reference derives from
the two matching #1240 reports with just the five accepted-record
digests replaced, by those at `16867593` (#1293), then by the Lean
v4.37.1 records (#1329), the #659 records, the ToyRequire proof update, the
paired Go proofs and the #1118 records. For the paired Go proofs, fresh
sample and full scans at `d2a89df9` reproduced both previous references.
Replacing each record digest once in each of those four reports reproduced
the fresh reports for the updated lock byte for byte. For #1118, a fresh
sample and full scan of the new records, with each new digest replaced once
by the old one, reproduced both previous references. Both formats include
the SHA-256 of every record, so even a model lock update changes both
profiles' report hashes.

Before fetching repositories or building workers, the observer checks
both exported inventories against the names and digests pinned in
`Bench.Compare.accepted`. The offline comparison suite checks the same
pins against the checkout. On drift, verify the accepted records and
independently check fresh sample and full reports. For a record-only
change, check that replacing each old digest once in each prior report
reproduces the new bytes exactly. Update the pins, both references,
the offline fixture and [sample provenance](Sample.md) together. The
fixture pins the SHA-256 of compact JSON `[records,[sample,full]]` with
sorted object keys and no trailing newline. Use ordered name and digest
pairs for the records and the independently verified `Evidence` fields
for each report pair. Never derive expected hashes from a candidate's
output.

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
