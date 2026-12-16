# tasks/1104-parallel-jobs.md

phase: n/a (process issue #1104; first user is #1103)
goal: `mitos-mutants` judges up to `--jobs N` cases at once and judges one `--shard I/N` share of the case directory, through one scheduler (`MitosGate.Parallel`) whose control flow is proved for every answer the IO layer could give; `--generate --shard` uses the same `byMod` shards; `lake test` and `mitos-gate cheats` are unchanged
statement: none (tooling task)
touches: gate/MitosGate/Parallel.lean, gate/MitosGate/Parallel/, gate/MitosGate/Cheats.lean (the `Sched` block moves out, `runner_done` stays), gate/MitosGate/SuitesAudit.lean (roots), gate-test/MitosGateTest/Suite/Parallel.lean, gate-test/MitosGateTest/Registry.lean (one line), eval/mutants/Main.lean, eval/mutants/GenTest.lean, eval/mutants/Mutants/Gen.lean, eval/mutants/Mutants/Verdict.lean, tasks/1104-parallel-jobs.md
must_not_touch: statements.lock, models.lock, core/, eval/cheats/, .github/, the root lakefile.toml, lean-toolchain and lake-manifest.json, `gate-test/MitosGateTest/Driver.lean` (PR 2), `gate/MitosGate/CheatsRun.lean` (PR 3), plan/, models
checks: build, imports, lock, cheats (the corpus is untouched, `CheatsRun` compiles unchanged), `lake test`, `lake --dir eval/mutants test`, `lake --dir eval/mutants exe mitos-mutants --prepare <dir>`, pre-pr-check
budget: 8 iterations · tokens not metered. Build budget: one heavy build at a time; no full cheat corpus outside CI; no `--paranoid` mutants run (the container has no sandbox).
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

[#1104](https://github.com/kitimark/mitos/issues/1104) and its two design comments: PR 1 of three.
`lake test` (`Driver.runAll`), `mitos-gate cheats` (`CheatsRun.schedule`) and, for #1103,
`mitos-mutants` each run N jobs their own way. PR 1 adds the module and gives it one user,
`mitos-mutants`. PR 2 (`lake test` onto batches, after #1102) and PR 3 (`cheats` onto `runJobs`)
follow, so neither working tool changes here. The `Sched` model moves from `Cheats.lean` to
`Parallel/Sched.lean` with its theorems unchanged, and `Cheats` exports it, so `CheatsRun` and
`runner_done` compile as before.

## Design

depth: build (the module is built and proved in this PR).
revisit_when: re-check `gate-test/MitosGateTest/Registry.lean` after #1102 merges; its tag and discovery change may replace the registry line.
modules:
- `Parallel/Sched.lean`: the scheduler model, moved (copies `Cheats.lean` lines 1357 to 1489 unchanged), plus two fixtures. No imports, so `SuitesAudit` can audit it.
- `Parallel/Reorder.lean`: the buffer that releases results in input order, with `drain_spec`, `push_spec`, `good_complete`. No imports.
- `Parallel.lean`: operations (`Op`), the log (`Ev`), the state (`Core`), the program (`loop`, a CSLib `FreeM`), the proofs about it for every answer (`Trace`, `Outcome`, `loop_spec`, `program_spec`, `ok_spec`, `loop_not_outOfFuel`), `assemble`, the IO handler and `runJobs`. It re-exports `Shard` and `byMod` from `IndexMod`.
types: `Op γ ι` (`launch`, `await`, `done`, `ready`), `Ev γ`, `Core γ`, `Failure`, `Hooks β`. `runJobs n items run heavy hooks : IO (Array (Except IO.Error β))`.
statements: `loop_spec` (the run's log is a `Trace` of the model, whatever `await` answers), `loop_not_outOfFuel` (fuel `2 * len + 1` never runs out), `program_spec`, `ok_spec` (a run that ends launches each job once in input order, reports each once, releases each once in input order with its own result, and its results assemble), `assemble_sound`, `assemble_complete`, `drain_spec`, `push_spec`, `Reach.inv` (moved).
reuse: `IndexMod.byMod`, `IndexMod.Shard`, `Sched` and its theorems, `Cslib.FreeM` (`FreeM.lift`, `FreeM.liftM`); core `List` lemmas (`List.nodup_append`, `List.range'_append`, `List.length_filter_lt_length_iff_exists`). `List.lookup` characterizations are local (`mem_of_lookup`, `lookup_of_mem`) because core has only `lookup_eq_some_iff`.
fixtures: `Parallel.Fixture.reversedPair`, `heavyAlone`, `oneAtATime`, `foreignAnswerRejected`, `repeatedAnswerRejected`, `noJobs`, `assembleInOrder`; `Parallel.Fixture.reorderHoldsUntilNext`, `heavyWaits`, `atMostN`; the suite `Suite/Parallel.lean` for real tasks.
threat_model: In scope: the scheduler's control flow, `assemble`, the reorder buffer and the `Hooks` order, each by the theorem above that states its result for every answer of `await`; `mitos-mutants`'s input-order output, which is `onReady`. A job that throws becomes INVALID for its own case (pinned by `Suite/Parallel.lean`); `--jobs` must be a positive number (parse refuses 0). A shard is a `byMod` share (`exactly_one_byMod`), and a shard run never claims the whole-set check (`Scope.shard`, `runPasses_shard`). Out of scope, each with its reason: (1) that the handler launches `run items[i]` and tags the task with `i`, and that `IO.waitAny'` returns a finished task of the list: Lean gives `IO.asTask` and `IO.waitAny'` no semantics to prove against, so `Suite/Parallel.lean` checks them on real tasks (results at their index while jobs end in reverse, at most `n` live, a heavy job alone, a thrown error at its index); (2) a job that never ends hangs the run: the job body owns its timeout, as `runJob` does for cheats; (3) the OS running no more threads than the model has running: a task is finished once `waitAny'` returns it; (4) job bodies (`judgeCase`, the lake comparator, the sandbox) and the lint, which keep their own checks and run unchanged; (5) a hook that throws stops the run and leaves started tasks to the process exit, as cheats' progress line does today. Compiled code: `Parallel/Sched.lean` and `Parallel/Reorder.lean` are `SuitesAudit` roots (no `partial`, `unsafe`, `implemented_by`, `extern`, `init`, bad `csimp`), and so is `Parallel.Fixture`. `Parallel.lean` is not a root: it imports CSLib, and `SuitesAudit` reads every `csimp` entry of its environment, among them the `compile_inductive` entries that Mathlib's `Mathlib.Util.CompileInductive` adds (`Float.Model.rec.eq…` is not a theorem), so the audit refuses any closure that holds CSLib. Its source has no `partial`, `unsafe`, `implemented_by`, `extern` or `init`, and the review reads that; the follow-up issue tracks an audit that can read it.
cut_line: ships `Parallel`, its proofs, the suite, the mitos-mutants wiring (`--jobs`, judging `--shard`, `--generate --shard` by position) and the `Scope.shard` verdict. Leaves `mitos-mutants aggregate` (the whole-set check over shards), `runBatches`, `lake test` and `cheats` to the follow-up issue and PRs 2 and 3, and the nightly's `--jobs` to the owner (`.github/`).
deferrals: PR 2 (`lake test` onto batches) after #1102; PR 3 (`cheats` onto `runJobs`); the aggregate command and `runPasses_perm`; an audit of CSLib-importing gate modules.
owner_decisions: none in this PR; merging `gate/` and `gate-test/` stays with the owner.

## Done when
- [x] all `checks` pass locally (no sandbox: a stub `bwrap` ran three cases through the judging path, see the PR body)
- [x] no `sorry`, no new axioms
- [x] each in-scope function of `threat_model` has its characterizing theorem, proved
- [x] run-log record written (ops/runs/)
- PRs 2 and 3 write no run record, because #1214 removed the run log. Their numbers go in their PR bodies.
