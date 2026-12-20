# Measuring the GoEnv literal test

`goenv-bench` is an evaluation executable. Neither `mitos scan`, audit replay,
worker acceptance nor the adversarial tests use its predictions.

Check that the benchmark covers the current acme record and Lean version.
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
args=(--repos run/repos.tsv --clones "$work/clones" --worker-cache "$work/workers"
      --pinned examples/acme/Models/GoMod/Corpus --expect run/pinned-pairs.tsv --jobs 4)
run/.lake/build/bin/mitos scan "${args[@]}" --out "$work/setup"
"$bench" observe "${args[@]}" --out "$work/observe"
"$bench" full-first "${args[@]}" --out "$work/first"
"$bench" project-first "${args[@]}" --out "$work/second"
```

The acceptance record includes a shared model lock, so even a proof change
in another model can invalidate the benchmark pin.
The preflight checks coverage only. The gate validates the record on each scan.

Observation runs every normal worker job and checks that no successful
GoEnv reading occurs on a predicted absence. A comment can pass the search.
Every input containing either literal still needs extraction. Coverage is
restricted to the pinned acceptance record and Lean version. A different
record or version falls back to normal execution. A refused record aborts
through the gate. The experiment rejects alternate gates and result caches.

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
row in the control, the required record and Lean version, and an empty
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
