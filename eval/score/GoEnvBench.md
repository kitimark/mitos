# Measuring the GoEnv literal test

`goenv-bench` is an evaluation executable. Neither `mitos scan`, audit replay,
worker acceptance nor the adversarial tests use its predictions.

Check that the benchmark covers the checkout's GoEnv plugin and Lean version.
Then use a normal scan to populate the local clones and worker cache. Run
the observation before measuring pairs. Run from the repository root with
fresh output directories and the same clone and worker directories throughout.

```bash
lake build mitos-gate
lake --dir run build mitos
lake --dir eval/score build goenv-bench
bench=eval/score/.lake/build/bin/goenv-bench
"$bench" check || exit 2
work=$(mktemp -d)
eval/oracle/trace/fetch-pins.sh "$PWD/eval/oracle/testdata/upstream/GoMod"
args=(--repos run/repos.tsv --clones "$work/clones" --worker-cache "$work/workers"
      --pinned eval/oracle/testdata/upstream/GoMod --expect run/pinned-pairs.tsv --jobs 4)
run/.lake/build/bin/mitos scan "${args[@]}" --out "$work/setup"
"$bench" observe "${args[@]}" --out "$work/observe"
"$bench" full-first "${args[@]}" --out "$work/first"
"$bench" project-first "${args[@]}" --out "$work/second"
```

The benchmark holds a digest of the plugin's source and of every `Plugins`,
`Models` and `Mitos` module it imports, taken when the benchmark was built.
No hash is committed. `check` compares it with the checkout, so after an edit
to one of those files, build the benchmark again.
The preflight checks coverage only. The gate runs gates 0 and 1 on each scan.

Observation runs every normal worker job and checks that no successful
GoEnv reading occurs on a predicted absence. A comment can pass the search.
Every input containing either literal still needs extraction. Coverage is
restricted to the sources and Lean version the benchmark was built from. Other
sources or another version fall back to normal execution. A plugin the gate
refuses aborts the scan. The experiment rejects alternate gates and result caches.

In a pair, both arms read Git and select files independently. The projection
omits only the predicted GoEnv launches and reconstructs their positions.
Both arms use sibling temporary directories. Each interval covers preparation,
extraction, assembly and writing both reports. Observation, comparison and
copying the full reports to `--out` are outside those intervals. Only the full
reports survive. Any abort or mismatch exits 2. Matching scans return the
full scan's exit code, including 1 for a failed file.

## What a pair can establish

`assess` checks ordered readings, exit codes and both reports before it
can label a pair evidence for review. For clean scans it also compares two
ordered lists of texts. The projection records the inputs of the launches
it omitted. The full scan independently collects the first occurrence of
each predicted absence that returned a successful, empty GoEnv row.
Matching file paths and zero readings alone would miss a change to a
file's text. These lists stay in memory and only their counts are logged.

| Observation | Exit | Evidence for review |
| --- | --- | --- |
| Abort, different readings, codes or reports, or different lists on a clean pair | 2 | No |
| Identical unclean results, including a timeout or refused marks | 1 | No |
| Clean full execution in both arms, including missing proof coverage | 0 | No |
| Clean exact match with at least one confirmed omission | 0 | Yes |

`confirmed_sound` proves that every confirmed text has a successful empty
row in the control, the required sources and Lean version, and an empty
extractor result. `assess_iff` requires the same nonempty list in both arms
for the last row of the table. `review_control` ties that verdict to the
runner's exit code and proves every selected file in the control was read.
A successful control says nothing about a future worker launch.

## Production policy

Keep full execution. No benchmark verdict authorizes skipping a worker.
Acceptance, adversarial tests and audit replay always use their ordinary
paths. Selection, size and UTF-8 checks, per-file isolation and timeouts
remain in force. A skip, refusal, error or timeout cannot certify an
empty result.

Alternate the two orders over repeated pairs. Record repeat scans separately.
The reported projection interval estimates what an approved implementation
might cost. The complete benchmark pays for both scans. Before considering
a production change, the owner must review exact parity and repeatable
end-to-end gains and decide what operational evidence could replace an
omitted launch while preserving failures. A proof about extractor output
alone cannot satisfy that requirement.

## First scans on all 13 repositories after #1309

[Issue #1253](https://github.com/kitimark/mitos/issues/1253) asks whether
the worker launches saved by a literal test reduce first-scan time while
preserving the results. After [#1309](https://github.com/kitimark/mitos/pull/1309)
required a successful empty control row for each omitted text, we ran
both orders at [`a31e8326`](https://github.com/kitimark/mitos/commit/a31e832671245b7c076a16d913e93e2075bcd2e8).

Each row below is one pair on the same Linux x86-64 host with a four-CPU quota,
four jobs, all 13 [pinned repositories](../../run/repos.tsv) already
cloned, five prebuilt workers and no result cache. Both arms ran under the same
networkless outer sandbox. Worker hashes and timestamps stayed fixed.
The intervals include both output writes. The last column measures the
whole command, including the independent comparison.

| First arm | Full (s) | Projection (s) | Time saved (s) | Reduction | Whole command (s) |
|---|---:|---:|---:|---:|---:|
| Full | 619.212 | 321.597 | 297.615 | 48.1% | 962.456 |
| Projection | 613.322 | 352.444 | 260.878 | 42.5% | 992.087 |

The median paired reduction was **45.3%** (279 s). The GoEnv phase
fell from 295.019 to 21.948 s in the first pair and from 275.221 to
19.910 s in the second. GoImport ran the same work in both arms, yet
its times also changed (295.536 to 270.855 s and 308.672 to 302.587 s).
Two pairs on one host give a range for this experiment. Some of the
difference comes from timing variation in other phases.

Each pair exited 0 and confirmed the same 27,302 omissions against
27,842 distinct successful GoEnv inputs. The projection still ran 540
GoEnv launches and retained all 891 readings. Ordered readings and both
reports matched exactly within each pair. Both full scans matched the
hashes pinned at that revision. Each had 57,959 file and plugin rows, 202,288 facts,
2,715 edges, 199,449 unresolved entries, 32 skips, no failures and no refusals.

Compare the two retained full reports with each other. The
[reference for these measurements](https://github.com/kitimark/mitos/blob/a31e832671245b7c076a16d913e93e2075bcd2e8/tools/Bench/Compare.lean)
is the one at their revision. An exit of
zero alone also allows a run with no applicable projection. Check the
confirmed omission count in each log.

```sh
for file in graph.json graph.md; do
  cmp "$work/first/$file" "$work/second/$file" || exit 1
  sha256sum "$work/first/$file"
done
```

### Repeat scans on a smaller workload

Before the pairs, observation on [Sample v1](../../tools/Bench/Sample.md)
ran all workers and found 193 distinct successful GoEnv inputs, 187
absences and 11 readings. Each full arm above also ran the observation
check on all 13 repositories.

For a separate cache check, the regular runner took 20.900 s to populate
an empty result cache on Sample v1. Three repeats took 8.208, 8.706 and
7.240 s (median 8.208 s). All 390 rows were fresh on the first run and
reused on each repeat. Both reports matched the sample reference of that
revision on every run. These times include process startup and apply only to the
sample. To reproduce, set `sample` to the prepared fixture directory with
`repos.tsv` and `clones`, then use a new result directory.

```bash
lake --dir run build mitos-run
repeat=$(mktemp -d)
mkdir "$repeat/cache"
for pass in prime one two three; do
  time run/.lake/build/bin/mitos-run graph --repos "$sample/repos.tsv" \
    --clones "$sample/clones" --worker-cache "$work/workers" --jobs 4 \
    --result-cache "$repeat/cache" --out "$repeat/$pass" || exit 1
done
```

### Decision for production

Keep running GoEnv on every fresh, distinct input. The 45.3% reduction
measures a projection. Its independent full scan supplied the missing
worker results. A single scan cannot know whether a launch it omits
would have succeeded.

For example, `package main` cannot yield a GoEnv mark. The same input
can produce a successful empty response, a timeout or a gate refusal.
These lead to different reports and exit codes. In the
[runner](../../run/MitosRun/WorkerResponse.lean), `settle_empty_iff`
requires the correct files in order, exit zero and successful empty
replies for an all-empty batch. `worker_failure_exit` shows that any
failed worker or refused mark list retained in a finished report forces
exit 1. A rejected call aborts the scan with exit 2.

Successful duplicate sharing and the optional trusted result cache
retain their [existing rules](../../run/README.md). A literal search
supplies no successful response for either mechanism.
