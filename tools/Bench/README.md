# Measuring plugin acceptance

## Required PR checks

Whenever pull request CI selects acceptance, it schedules two separate
hosted runners, `accept-0` and `accept-1`. Each starts from the same build,
discovers the inventory again and runs whole-inventory lint before judging
its assigned records. One takes GhaUses and ToyRequire, the other takes all
remaining names. Every plugin still runs through the existing paranoid gate
and Git record check. The gates, sandbox limits and per-file workers stay
unchanged. The partition must be disjoint, exhaustive and nonempty on each
side. The selector falls back to the full PR inventory on invalid output.

`prove` requires a successful matrix and both acceptance artifacts. It
reconstructs the inventory and model lock from its own checkout and checks
the exact files, digests, gate transcripts, case order and key counts after
triage. Each manifest binds both workers' record inputs, the revision and
tree, workflow run and producing build attempt. Retrying a failed worker
can reuse a successful sibling from that same build. After a new build or
expired artifacts, rerun all jobs. An invalid receipt fails the gate.

Pushes to main and manual CI runs retain the serial lane. Revert the PR
that promoted parallel acceptance to restore serial PR checks. To compare
latency, report the span of both jobs, including queue skew, the sum of
runner times, and the elapsed time through `gate`. A shorter acceptance
span need not shorten the workflow if another job finishes later.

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
2. Report plugin and lint times. The in-process overhead is the total minus
   lint and selected plugin times. Job duration also includes setup and build.
   Parallel elapsed time spans the earlier start to the later finish. Total
   runner time is the sum of both job durations. Report medians and ranges.
3. Record maximum resident set size from GNU time per arm in KiB. This is a
   process peak, not simultaneous memory across two machines. Discard failed
   pairs and report the reason. Report queue skew and cache differences.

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
`@[mitos_suite]` declaration. The Lean driver sorts the gate and benchmark paths
together before assigning shards. Each file has its own digest, result and log.
The gate checks both directories against Git independently before verifying
those records. Changes under `tools/` select all lanes. Timing remains advisory.
