# One-runner acceptance experiment

This local benchmark checks whether one machine can judge the full plugin
inventory fast enough for PRs. It does not change the workflow or produce
evidence eligible for admission.

## Reproduce the scheduling and launch tests

Use a clean example workspace and the pinned Lean toolchain on Linux with
Bubblewrap. Run as a regular user. Each trial needs a fresh output path.
Run the trials one at a time, after the gate is built.

```bash
set -eu
export LAKE_NO_CACHE=1
lake build mitos-gate
out=$(mktemp -d)
bench=tools/Bench/AcceptanceOne.lean
time lake exe mitos-gate accept --all --lint-only
time lake exe mitos-gate accept --all --record
time lake env lean -DwarningAsError=true --run "$bench" native 5 "$out/native"
time lake env lean -DwarningAsError=true --run "$bench" lake 5 "$out/lake"
lake env lean --run "$bench" compare "$out/lake" "$out/native"
git diff --exit-code HEAD -- examples/acme
```

Both modes run one full lint pass, then put every plugin on a single queue.
Change 5 to any value from 1 to 5 to cap concurrency. The scheduler joins
every child and returns logs in inventory order. Each record runs in a
private writable copy of the accepted directory. The gate still creates
a fresh judging directory for every plugin. All three comparators run
with `--paranoid`. No proof, export or verdict is reused.

* `lake` uses the current PR worker's lint and isolated per-plugin commands.
* `native` calls the already built gate with the same child arguments.
  The full inventory and Git checks run at the batch boundaries. Each
  private record tree must match the original before it is discarded.
  This mode requires a freshly built, trusted gate binary.

The script prints monotonic wall times and Lean profiler events. Concurrent
times overlap. The outer shell timer includes Lake and Lean startup.
`verify DIR` rechecks the trial manifest, all file digests, the model lock,
lint, complete gate logs and each corpus case against the checkout. For the
existing coverage check it splits the single log set in memory. `compare`
also requires both runs to agree on module counts and all corpus results,
ignoring the built-check duration. To test rejection, copy one completed
directory, truncate a record log in the copy, and run `verify` on that copy.

## Historical measurements

The local experiments used 36d1cca7 and Lean 4.36.0. The current toolchain
and the set of paranoid kernels have changed since then. Use the current
gate and its verifier together when repeating the trial.

### Hosted PR baseline

These are four successful GitHub Actions runs on different revisions with
the same five plugins. Times come from the workers' `accept-ci total` lines
in seconds. They include lint and evidence collection and exclude job startup,
checkout, artifact transfer and final upload. Each worker ran up to two
records concurrently with paranoid checking.

| PR and CI run | accept-0 | accept-1 | Sum of worker seconds |
| --- | ---: | ---: | ---: |
| [#1304](https://github.com/kitimark/mitos/actions/runs/50622913425) | 142.2 | 234.4 | 376.7 |
| [#1298](https://github.com/kitimark/mitos/actions/runs/50624791953) | 129.3 | 247.5 | 376.8 |
| [#1305](https://github.com/kitimark/mitos/actions/runs/50635471392) | 151.2 | 235.2 | 386.4 |
| [#1308](https://github.com/kitimark/mitos/actions/runs/50637708208) | 177.9 | 240.7 | 418.6 |

The second worker finished last in each pair. On #1308 it ran GoEnv and
GoImport for 142 and 128 seconds, then GoMod took 105 seconds in the freed
slot. The other worker's two plugins took 169 and 148 seconds. A shared
queue with five slots avoids the second wave, but the five records compete
for one runner's CPU and memory. For that run the acceptance job logs span
about 229 and 298 seconds respectively. The concurrent
[third cheat shard](https://github.com/kitimark/mitos/actions/runs/50637708208/job/156250979740)
spans about 517 seconds. Acceptance had slack on that run.

### Local serial profile

This host had four CPU cores by quota, 16 GiB of memory, a warm judge-core
build and `LAKE_NO_CACHE=1`. Lake needs `/run/user`. On a host without that
directory, prefix each benchmark command with
`bwrap --dev-bind / / --tmpfs /run --dir /run/user --` to provide it privately.
The gate and Lake still use their normal nested sandboxes.

One serial `--all --record` run took 732.5 seconds. The separate full lint run
took 12.3 seconds. Sampling active child processes about every
150 ms gave these approximate elapsed times, including their subprocesses.
The first examples comparator started before sampling, so its measurement
is incomplete. Some standalone profiling ran alongside the serial control.

| Plugin | Examples comparator | Adequacy comparator | Plugin comparator | Worker build |
| --- | ---: | ---: | ---: | ---: |
| GhaUses | ≥19.0 | 61.5 | 39.7 | 2.0 |
| GoEnv | 32.7 | 78.2 | 46.2 | 1.8 |
| GoImport | 32.9 | 63.2 | 44.9 | 2.0 |
| GoMod | 33.1 | 51.2 | 42.4 | 3.1 |
| ToyRequire | 32.7 | 42.9 | 40.9 | 1.4 |

The three comparators account for over 90% of serial record time. They build
and export modules, compare statements and run bundled checkers in sequence.
For example, GoEnv's adequacy module took about 4.3 seconds to build within
its 78.2-second comparator. Reducing elaboration alone has limited upside.
Preserve all the checkers and overlap independent plugin judgments.

### One-runner results

One run per mode in this order on the same local machine, with the same
committed models, private record copies and a warm judge-core build. Wall
time includes launching the benchmark. Five records ran together. The
memory column is the largest observed cgroup usage, sampled every 0.5
seconds. It includes other processes and filesystem cache.

| Mode | Lint | Record range, overlapping | Wall | Memory |
| --- | ---: | ---: | ---: | ---: |
| Prebuilt gate | 3.47 s | 239–289 s | 296.46 s | 2.95 GiB |
| Current Lake commands | 11.16 s | 268–316 s | 331.03 s | 3.74 GiB |

The serial reference took about 745 seconds including the separate lint
measurement. The two single-runner trials saved about 60% and 56% respectively
against that reference. Most of the gain is available with the existing
per-record commands. Direct launch removed repeated Lake invocations and
inventory scans. Only 7.69 seconds of the 34.57-second difference came from
lint. The remaining difference includes host variability and contention.
The prebuilt run used about 1,118 cgroup CPU seconds in 296 seconds on a
four-CPU machine. Adding slots beyond the five plugins cannot help here.

All 40 gate passes, five verdicts and 92 case results matched the serial
output after normalizing only the built-check duration. The example workspace
stayed clean. A truncated log failed the manifest check. A copy with a case
removed and the manifest digest updated failed transcript verification.

### Decision

Try the shared queue on a hosted runner before replacing the PR jobs.
The local result supports consolidation for runner cost. It does not establish
lower PR latency than two concurrent hosted machines. Compare the time from
the first acceptance job starting to the last finishing, total runner seconds,
peak memory and time through `gate`. Alternate the current pair and single
runner on the same revision and cache state. Require matching transcripts
and clean records in every trial. Include a cold run and a failed-child retry.

For a production change, keep the serial main control. Give the PR job a
distinct name such as `accept-one`. Update `Workflow/CiSelect.lean`,
`Workflow/Evidence.lean`, the lane script, artifact download, verifier and
routing tests together. The trusted `prove` job must recompute inventory,
model lock and case expectations from its checkout, require exactly one
manifest bound to the run, build attempt, revision and tree, and reject
missing, duplicate or stale results. Use a dedicated one-runner evidence
format. This benchmark uses local trial identities and must stay outside
that path. A retry now repeats the full job.
