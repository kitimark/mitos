# Profile a Lean change

## 1. Freeze the comparison

Record the revision, toolchain, input inventory, command, CPU quota, worker and thread
counts, timeouts, verification flags and cache state. Give each variant its own build
and logs. Reproduce the slow path and a known failure. Separate cold and warmed runs.
Include setup in the metric if the user pays for it.

## 2. Find the slow path

**Build or proof.** Build dependencies once. Run the file directly so a cached Lake
target cannot hide elaboration. Try this from the Mitos root in Bash with the pinned
toolchain. Check that each command succeeds.

```bash
out=$(mktemp -d)
lake build mitos-gate
file=gate/MitosGate/CheatsRun.lean
lake env lean --profile "$file" >"$out/elab.txt" 2>&1
lake env lean -Dtrace.profiler=true -Dtrace.profiler.output="$out/lean.json" "$file"
```

Read the import cost and declaration or tactic times in `elab.txt`. Inspect the
[Lean trace](https://lean-lang.org/doc/api/Lean/Util/Profiler.html) locally in Firefox
Profiler. Avoid counting nested calls twice. Try narrowing a costly import or replacing
broad proof search with a specific lemma. Recheck the proof and time a real rebuild
under the original Lake options.

**Native runtime.** Profile the built executable separately. Sample the process tree
with `perf record -g` where permitted, or time stages with `IO.monoMsNow` in a scratch
build. Record counts, CPU time and elapsed time. Include Lake, `leanexport` and
`leanchecker` children. A parent waiting for a child can look cheap in a CPU profile.
Inspect idle slots and the last jobs to finish. Overlapping job times cannot be summed
to get wall time.

## 3. Test one explanation

- **Pure computation dominates.** Keep the simple definition. Try an index, a single pass
  or a tail-recursive worker. Where compiler substitutions are permitted, prove a
  parameter-free equality such as `@[csimp] theorem spec_eq_fast : @spec = @fast`.
  Introduce arguments inside the proof with `funext`. Place the theorem before callers,
  rebuild them and inspect a compiled call or runtime trace. A definition in the binary
  alone cannot tell you whether the caller used it.
- **Launches or builds repeat.** Count them per job. Remove one redundant launch and
  recount. Before sharing work, list every input that can change the result, including
  toolchain, flags and data read during compilation. Test changed, missing and damaged
  inputs and concurrent writers. Verify the fallback. Never share a judgment's writable
  outputs or cache a verdict.
- **Workers wait.** Hold the CPU budget fixed. Try starting measured long jobs earlier
  or reducing nested parallelism. Compare elapsed time, total worker time and peak memory.
  Check timeouts, isolation, cleanup and deterministic reporting under a different order.

See `finishedRows_eq_indexedRows` in [CheatsRun.lean](../../../../gate/MitosGate/CheatsRun.lean).
One index replaces repeated searches. The first result for a duplicate key must still win.
Inspect the call from `runCorpus` in `.lake/build/ir/MitosGate/CheatsRun.c` when available.
Keep `@[csimp]` out of submitted plugins. Preserve compiler audits and axiom checks.
If a cost belongs to an upstream tool, distinguish a patched-tool experiment from a
fix that works on the pinned toolchain.

For a process example, [#1394](https://github.com/kitimark/mitos/pull/1394) reused
verified model exports. On the same binary and two inputs, removing the cache stamp
raised exporter launches from four to eight. Comparator calls stayed at six and kernel
checker launches at five. Counting those separately distinguishes saved work from
a skipped verification. Repeat the probe for your own inputs.

## 4. Check the runner end to end

For a quick probe insert `admit lib_dyadic_interval` after `600`. For the full run
omit the case names. Use an isolated checkout with a fresh log directory per run.
Save the outputs before running again.

```bash
out=$(mktemp -d)
export LEAN_NUM_THREADS=4
status=0
{ time lake env .lake/build/bin/mitos-gate cheats --jobs 4 --timeout 600 \
    >"$out/table" 2>"$out/progress"; } 2>"$out/time" || status=$?
cp -R .lake/cheats "$out/logs"
test "$status" -eq 0
```

- For a full run, take every non-hidden directory in `eval/cheats` and pair it with
  both `lint` and `comparator`. Require exactly one row per key in `logs/timing.tsv`
  and a fresh log per key on each side. Fail on duplicates, omissions or timeouts.
- Compare the complete output table including guards. For each key compare the verdict,
  rejection gate, gate sequence, exit code and timeout flag. Ignore only identified
  timing fields. Completion order can vary. Delete one row in a scratch copy and confirm
  the comparison fails even when the printed summary still says success.
- Run the [affected checks](../../../../docs/process.md#what-runs-where). Confirm that
  comparator and kernel work still runs. Keep local runner time, hosted shard time and
  total CI time separate.

## 5. Decide

Alternate baseline and candidate on the same machine. Use the benchmark checklist for
repetitions and noise. Report elapsed time before and after, trial counts, median and
range, the counter that explains the change, parity results and the cost in cold starts,
memory or storage. Label a single run preliminary. Keep raw logs and commands with the
result. Drop a change that only wins the microbenchmark.
