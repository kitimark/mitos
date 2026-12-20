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

Alternate the two orders over repeated pairs. Record repeat scans separately.
The reported projection interval estimates what an approved implementation
might cost. The complete benchmark pays for both scans. The proof covers the
extractor's mathematical output and cannot predict a worker failure or timeout.
Any production shortcut needs separate owner and policy review.
