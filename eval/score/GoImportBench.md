# Measuring the GoImport literal test

`goimport-bench` compares two ways to scan the same inputs. The full scan
runs all the workers. In the experimental scan, GoImport can omit an
extraction only for a selected, decoded input with no `import` substring,
when the benchmark was built from the checkout's plugin sources and Lean version. Both scans stage
the files, run all other plugins normally and write both reports. Only
the full scan's reports reach the requested directory.

A GoImport observation requires a preceding `import` token. The shared lexer
anchors that token in the source. The [model proof](Score/GoImport.lean)
connects this requirement to the executable search, and
[`mark_bytes`](GoImportBench.lean) shows that every mark requires those
literal bytes in the original Git blob. The converse would be false.
Comments and identifiers such as `imported` still go through the worker.
So do escaped paths. The [anchoring limitation in #983](https://github.com/kitimark/mitos/issues/983)
and its corpus exceptions are unchanged.

## Reproduce on the 13 pinned repositories

Run from a trusted repository root on Linux with the usual sandbox support.
Use local clones and prebuilt workers throughout the timed pairs. A normal
setup scan populates both caches on a new host.

```bash
set -eu
lake build mitos-gate
lake --dir run build mitos
lake --dir eval/score build goimport-bench
bench=eval/score/.lake/build/bin/goimport-bench
"$bench" check
work=$(mktemp -d)
eval/oracle/trace/fetch-pins.sh "$PWD/eval/oracle/testdata/upstream/GoMod"
args=(--repos run/repos.tsv --clones "$work/clones" --worker-cache "$work/workers"
      --pinned eval/oracle/testdata/upstream/GoMod --expect run/pinned-pairs.tsv --jobs 4)
run/.lake/build/bin/mitos scan "${args[@]}" --out "$work/setup"
for mode in observe full-first project-first; do
  "$bench" "$mode" "${args[@]}" --out "$work/$mode"
  for file in graph.json graph.md; do
    cmp "$work/setup/$file" "$work/$mode/$file"
  done
done
```

`check` compares the digest of the plugin's sources from the build with the checkout, and the Lean
version. On a scan with
missing coverage, the ordinary gate and full execution still apply.
`observe` checks predictions after a full scan. Alternate gate paths,
a different Mitos root and result caches are refused in the experiment.

The [shared comparison](Score/LiteralBench.lean) checks ordered readings,
exit codes and exact report bytes. In each clean pair it also matches
every omitted text, in order, to an independently observed successful,
empty control row. Inspect the confirmed count in both orders. An exit
of zero with no qualifying projection gives no evidence about savings.
Errors and mismatches abort with exit 2. Identical unclean scans retain
exit 1 and cannot qualify. The [GoEnv comparison](GoEnvBench.md#what-a-pair-can-establish)
uses the same rules with a different proof and pin.

Compare the full and projected intervals within each pair. Each covers
preparation through both writes, excluding observation and comparison.
Measure repeats separately with the normal runner and a result cache.
The [earlier worker profile](GoImportProfile.md) reports startup costs.
Those costs and the launch count alone do not establish an end-to-end gain.

**Keep full production execution.** The proof determines a successful
extractor's output. It cannot rule out a future launch error, refusal
or timeout. The benchmark has no authority to change normal scans,
verification, acceptance or audit replay.
