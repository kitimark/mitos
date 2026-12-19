# Measuring plugin acceptance

The trial in [#1248](https://github.com/kitimark/mitos/issues/1248) has no role in
admission. The required CI lane still runs the serial lint and record commands.
The gate still requires `prove`. To stop collecting timings, disable the
**Acceptance timing trial** workflow. No change to CI routing is needed.

For each arm use a clean, private checkout of the same revision, Linux sandbox
support and a separate writable build tree. The workflow runs two repetitions
on fresh hosted runners. Each starts from the usual main cache when available.
For one arm locally, set `arm` to `serial`, `left` or `right` and run

```sh
export LAKE_NO_CACHE=1
lake build mitos-gate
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

These are diagnostic logs. Any future change to admission needs a separate,
fail-closed evidence verifier and owner review. Keep both cheat modes and
the current sandbox limits.
