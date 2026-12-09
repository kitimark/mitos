# CHECK: the synthesized P3-004 sketch (#665)

Result: **pass**. The two new modules type-check with **0 `sorry`**, every statement and fixture
is proved, and every new theorem uses only `propext`, `Quot.sound` and `Classical.choice`. The
check ran on core's own sources at `1e56275`. Five Mathlib modules were stand-ins, because no
Mathlib `.olean` was reachable. The real `cd core && lake build` did not run here. It is the PR
owner's first step (see Not covered).

## Files

| Path | Lines | Change |
|---|---|---|
| `core/Mitos/Core/Spec/Run.lean` | 311 | new |
| `core/Mitos/Core/Spec.lean` | 10 | one line: `public import Mitos.Core.Spec.Run` |
| `core/Mitos/Proofs/Run.lean` | 58 | new |

`sketch.diff` is the whole change against `1e56275`. The same files sit uncommitted in the
worktree `/tmp/wt665-final`, detached at `1e56275`.

When the design PR lands, this folder, `RATIONALE.md` and `OWNER-CALLS.md` go under
`tasks/P3-004-run-spec/`, as `tasks/510-outside-author-fact/` does. The task file names the probes
by that path.

## The check project

- **Why a stand-in.** No Mathlib `.olean` is on this machine. The agent proxy refuses the Mathlib
  cache host, so `lake exe cache get` cannot run. The brief forbids building Mathlib from source,
  and nothing was routed around the refusal.
- **What is verbatim.** `Mitos/` and `Challenge/` were copied from the worktree, and `diff -r`
  against the worktree is empty. So `Mitos.Impl.resolve`, `Mitos.Proofs.resolve_sound` and the
  Challenge are the repository's own.
- **Libraries.** The lakefile copies core's three lean_libs, with the same globs and
  `requiresModuleSystem = true`.
- **What stands in.** Five Mathlib modules, which are exactly the five that core's existing files
  import. `Run.lean` imports none of them.

| Stand-in (`check-project/Mathlib/`) | Holds | Against the pinned source |
|---|---|---|
| `Data/Set/Operations.lean` | `Set` (a structure with ctor `ofPred`), its membership, `Set.InjOn`, `{x \| p}` | same shape as the lock's `ext` lines for `Set` |
| `Basic/ExistsUnique.lean` | `ExistsUnique`, `∃!`, `.intro`, `.unique` | same statements |
| `Data/List/Nodup.lean` | `List.Nodup.of_map`, `List.inj_on_of_nodup_map` | Mathlib's proofs |
| `Data/List/Defs.lean` | `List.pwFilter`, `List.dedup` | the same definitions as Batteries' `@[expose] def pwFilter` (a `foldr`) and Mathlib's `dedup := pwFilter (· ≠ ·)` under `@[expose] public section`, read in the package sources at the pinned revs |
| `Data/List/Dedup.lean` | `List.mem_dedup`, `List.nodup_dedup` | proved |

The opus runner's stand-ins for `Mathlib.Data.List.Sigma` (`nodup_zipIdx_map_snd`) and
`Mathlib.Data.List.Basic` (`filterMap_congr`) are gone. The sketch builds without them.

`check-project/make-check.sh <checkout with the sketch> <dest>` rebuilds the project. It was
rerun from this folder into a fresh directory, and it built and passed the compiled-code probe.

## Command and result

```
bash sketch/check-project/make-check.sh /tmp/wt665-final /tmp/final665-check
cd /tmp/final665-check && rm -rf .lake && \
  flock /tmp/mitos-lean-build.lock timeout 1500 \
  lake build Mitos.Core.Spec.Run Mitos.Core.Spec Mitos.Proofs.Run Challenge.Resolver
```

- The build exits 0 with `Build completed successfully (47 jobs)`. It took 5.8 s wall from an empty
  `.lake`, in one run on a shared machine, holding the build lock.
- The new modules took 855 ms (`Mitos.Core.Spec.Run`) and 667 ms (`Mitos.Proofs.Run`, whose time
  includes the two `decide` fixtures through `Impl.resolve`). `Mitos.Core.Spec` took 302 ms and
  `Challenge.Resolver` 278 ms.
- The toolchain was `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit
  611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`, the repository's `lean-toolchain`.
- **Sorry count: 0.** `grep -cw sorry` finds 0 in both new files, and neither file has
  `native_decide`. The build prints no message that names either file. The log's 14
  `declaration uses 'sorry'` warnings are all in `core/Challenge/Resolver.lean`. They are the
  Challenge's own holes, unchanged.
- The Challenge still elaborates with `Mitos.Core.Spec` importing `Spec.Run`, so no new name
  shadows a name that the Challenge uses.

## Axioms

`lake env lean probe/Axioms.lean`:

| Theorem | Axioms |
|---|---|
| `Mitos.Run.admit_admitted`, `admit_accounts`, `admit_wellFormed`, `eq_admit_iff` | `propext`, `Classical.choice`, `Quot.sound` |
| `Mitos.Run.chainOf_eq_some`, `graph_keeps_edges`, `eq_graph_iff` | `propext`, `Quot.sound` |
| `Mitos.Run.graph_evidenced` | `propext`, `Classical.choice`, `Quot.sound` |
| `Mitos.Run.Examples.admit_readings`, `graph_readings`, `forged_key_not_admitted`, `moved_fact_not_admitted` | `propext`, `Classical.choice`, `Quot.sound` |
| `Mitos.Proofs.graph_evidenced_impl`, `graph_keeps_edges_impl` | `propext`, `Classical.choice`, `Quot.sound` |
| `Mitos.Proofs.graph_resolve_chain`, `graph_resolve_gap` | `propext`, `Classical.choice`, `Quot.sound` |

These are the standard axioms only, as exit criterion 2 asks of `graph_evidenced_impl`.

## Lock lines

`probe/Listed.lean` applies the rule of `MitosGate.Lock.nameListed` (declared by source, and not
internal) to the compiled module. It finds **47 new lines**, all in `Mitos.Run`:

- 24 for the structures. `Mark` and `Reading` each have an inductive, a ctor, their projections,
  `instDecidableEq…` and `instRepr…`, which gives 8 and 10 lines. `Evidence` gives 6.
- 5 for `admit`, `Admitted`, `chainOf`, `graph` and `EveryEdgeEvidenced`.
- 8 for the spec theorems: `admit_admitted`, `admit_accounts`, `admit_wellFormed`, `eq_admit_iff`,
  `chainOf_eq_some`, `graph_keeps_edges`, `graph_evidenced` and `eq_graph_iff`.
- 10 in `Examples`: 6 defs and 4 theorems.

`probe/ExtReach.lean` walks every declaration of the module, the private ones and the proofs
included. It reaches 190 `Init` constants, 78 core constants, and no Mathlib, Batteries or CSLib
constant. So there is **no `ext` line**. No existing line moves, because no existing file changes
except `Spec.lean`'s import list. The private helpers (`admitted_eq`, `of_find?_id`, `find?_id`,
`chainOf_derivation`, `chain_facts_mem`, `filterMap_eq_self`, `mem_graph` and `evidence_eq`) are
internal names, so none of them gets a line. `Proofs/Run.lean` is outside the lock's
`Mitos.Core` prefix. The real `lake exe mitos-gate lock` did not run.

## A small concrete run

`probe/Usage.lean` type-checks the rationale's call sites. Then it runs the compiled code with
`#eval`:

```
[1]                    -- refused positions of Examples.readings (midChar)
[0, 2]                 -- ids of Run.admit Examples.readings
[(direct 0 2, web, sdk, [], [(0, web, a1, go.mod, 3, 3, sdk), (2, sdk, b2, go.mod, 7, 3, sdk)])]
[(bound 0 1 2, web, orders, [deploy], [(0, web, a, app.env, 0, 12, DATABASE_URL),
   (1, deploy, c, web.yaml, 0, 12, DATABASE_URL), (2, orders, d, service.yaml, 0, 9, orders-db)])]
[]                     -- refused positions of Proofs.chainReadings
```

Each line gives the edge key, the two repositories, `through`, and each chain fact's
`(id, repo, rev, path, start, len, key)`. These are the fields `graph.json` prints.

## Compiled code

- **`probe/CompiledCode.lean`** passes at the sketch: `compiled code is the kernel definition: 52
  core constants walked from admit, chainOf and graph (1 recursion twins Lean wrote:
  [Mitos.splitBytes._unsafe_rec]); 47 toolchain or package constants at the boundary`.
  - `splitBytes` is well-founded recursion, so Lean writes a `partial` twin for it. The twin is in
    the same module and has no source range. The probe allows that twin, as
    `MitosGate.WatchAudit.otherCode` does (`gate/MitosGate/Watch.lean:36-50`), and walks its body.
- **`probe/Attach.lean`.** Lean refuses each attribute from an importing module:

  ```
  error: Cannot add attribute `[implemented_by]` to declaration `Mitos.Run.admit` because it is in an imported module
  error: Cannot add attribute `[extern]` to declaration `Mitos.Run.admit` because it is in an imported module
  error: Cannot add attribute `[init]` to declaration `Mitos.Run.admit` because it is in an imported module
  error: Cannot add attribute `[builtin_init]` to declaration `Mitos.Run.admit` because it is in an imported module
  ```

  A `csimp` theorem is accepted from any module, if it proves `@f = @g` (mutant `c2` below).
- **The grep** at the head prints no line (exit 1):

  ```
  grep -nE '@\[|attribute|implemented_by|extern|csimp|init|partial|unsafe|opaque|macro|syntax|elab|run_cmd|#eval|meta ' \
    core/Mitos/Core/Spec/Run.lean core/Mitos/Proofs/Run.lean | grep -v ':@\[expose\] public section$'
  ```

## Mutants

The mutants are hand-written edits run through `mutants/mut.py`. The edit files are in
`mutants/`, and `results.jsonl` holds the raw results. Each mutant runs in four steps, and the
harness then restores the files:

1. **Phase 1.** Build `Mitos.Core.Spec.Run` with the mutant applied, and list the declarations
   whose own proof fails.
2. **Phase 2.** Replace every theorem proof in `Run.lean` with `sorry`, then build
   `Mitos.Proofs.Run`. The two `decide` fixtures through `Impl.resolve` then run on the mutated
   definitions alone, so a failure in a spec theorem does not hide them.
3. Run the grep.
4. Run the compiled-code probe, which works only when phase 2 builds.

The baseline, with no mutant applied, passes all four steps.

| Mutant | Edit (`Run.lean` unless noted) | Spec theorems and fixtures that refuse it | Fixtures through `Impl.resolve` that refuse it | grep | probe |
|---|---|---|---|---|---|
| `n1` | dense ids: number the readings after dropping the refused ones | `admit_admitted`, `admit_accounts`, `admit_readings` | `graph_resolve_gap` | none | not run |
| `n3` | `chainOf` takes the facts at positions `fs[r]?`, `fs[p]?` (direct case), not by id | `chainOf_eq_some` | `graph_resolve_gap` | none | not run |
| `n4′` | `graph` also drops the bound edges, which have chains. This is adapted: A's `graph` already drops an edge with no chain, which was B's `n4`. | `graph_keeps_edges`; `mem_graph`, proof only | `graph_resolve_chain` | none | not run |
| `n6` | `chainOf` swaps the binding and the provision of a bound chain | `chainOf_eq_some` | `graph_resolve_chain` | none | not run |
| `n7` | every fact gets id 0 | `admit_admitted`, `admit_accounts`, `admit_readings` | `graph_resolve_chain`, `graph_resolve_gap` | none | not run |
| `r1` | reorder: `admit` reverses its output | `admit_accounts`, `admit_readings`; `admit_admitted`, proof only | `graph_resolve_chain`, `graph_resolve_gap` | none | not run |
| `r2` | reorder: `graph` reverses the edges | `graph_keeps_edges`; `mem_graph`, proof only | none (each fixture has one edge) | none | pass |
| `c1` | `@[implemented_by admitNothing]` on `admit`, with `admitNothing _ := []` | none | none | line 31 | refused: `Mitos.Run.admit: implemented_by Mitos.Run.admitNothing` |
| `c2` | in `Impl/Resolve.lean`, a module `run/` imports: `admitAlias` with `@[implemented_by admitNothing]`, and `@[csimp] theorem : @Run.admit = @admitAlias := rfl` | none | none | none | refused: `Mitos.Run.admit: csimp Mitos.Impl.admit_eq_admitAlias replaces it with Mitos.Impl.admitAlias` |

Reading the table:

- **First refusers only.** When a theorem fails, Lean keeps it with `sorry` and goes on, so a
  theorem whose proof only cites a failed one still elaborates. The table therefore lists the
  first theorems whose own proofs fail. `eq_admit_iff` cites them and is also false on `n1`,
  `n7` and `r1`. `eq_graph_iff` is also false on `n3`, `n4′`, `n6` and `r2`.
- **Proof only.** On `r1`, `n4′` and `r2`, the marked theorem still holds. `Admitted` and
  `mem_graph` are about membership, which reordering or dropping keeps. Only their proof scripts,
  which follow the definition's shape, fail.
- **Every semantic mutant is refused by a theorem that is false on it.** `r2` is refused by
  `graph_keeps_edges` alone, because no fixture has two edges. `n3` is refused by
  `chainOf_eq_some` and `graph_resolve_gap`. Before the gap fixture was added, only the theorem
  refused it.
- **`c1` and `c2` pass every theorem and fixture**, because those read the kernel definition.
  Under `c2`, `probe/Usage.lean` prints `[]` for the ids of `admit Examples.readings`, `[0, 1, 2]`
  for its refused positions and `[]` for both graphs. That is what the runner would print. The
  grep misses `c2` because the edit is in another file. Only the probe refuses it.

## B's alternative, measured (`alt-option-chain/`)

B's shape for `graph` was applied to this sketch in `/tmp/final665-altB`: a `map` that keeps every
edge, with `Evidence.chain : Option Chain`. `alt-option-chain/*.diff` holds the two diffs.

- It builds with 0 `sorry`.
- The lock lists the same **47** names (`probe/Listed.lean` on both). `probe/Digest.lean` hashes
  each listed name's type, and its value when it is a definition. On both builds, the type or
  value of 7 names differs: `Evidence.mk`, `Evidence.chain`, `graph`, `EveryEdgeEvidenced`,
  `graph_keeps_edges`, `eq_graph_iff` and `Examples.graph_readings`. The real lock's digest did
  not run, so its line count may differ, for example on the `Evidence` line.
- `Run.lean` has 301 lines instead of 311. The private `filterMap_eq_self` helper goes, and
  `graph_keeps_edges` becomes a one-line `simp only` with no hypotheses.
- `eq_graph_iff` loses its hypotheses: `g = graph R fs ↔ g.map (·.edge) = (R fs).edges ∧ ∀ x ∈ g,
  x.chain = chainOf fs x.edge.key`.
- `EveryEdgeEvidenced` gains `∃ c, x.chain = some c ∧`.
- The diff changes 80 lines of `Run.lean` (45 removed, 35 added) and 8 of `Proofs/Run.lean`
  (4 removed, 4 added).

`OWNER-CALLS.md`, call 1, uses these numbers.

## Not covered (the PR owner's first steps)

- **The real build against Mathlib at `fc4f59e`.** That is `cd core && lake exe cache get && lake
  build`. The stand-ins hold only what core's other files need. The risks are a tactic difference
  and instance resolution under Mathlib. Every `simp` in the sketch is `simp only` with a listed
  set. `Run.lean` names no Mathlib constant, in a statement or in a proof (`probe/ExtReach.lean`).
- **Checks that need the real build**, none of which ran:
  - `cd core && lake check`
  - `lake exe mitos-gate lock` and `lock --check`
  - `cd core && lake comparator --paranoid`
  - `lake test` (`LockMeaning`)
  - `lake exe mitos-gate imports`
  - `.github/scripts/accept-plugins.sh --record`
  - the cheat corpus
- **Replay of the spec fixtures under `--paranoid`.** Whether the comparator replays them depends
  on what it exports. No spec fixture compares a `String` built from the non-ASCII file, and the
  `decide` fixtures in `Proofs/Run.lean` use ASCII text only. The comparator's solution module
  does not import `Proofs/Run.lean`.
- **`Proofs/Resolve/Nodup.lean`** is not in the targets. It needs Mathlib lemmas that the
  stand-ins lack, and no target imports it.

## Scratch locations

- `/tmp/wt665-final`: the worktree.
- `/tmp/final665-check`: the check project.
- `/tmp/final665-mut`: the mutant harness and its logs.
- `/tmp/final665-altB`: B's alternative.
- `/tmp/final665-repro`: the rebuild from this folder.

Nothing in `/home/claude/mitos` was touched beyond `git worktree add`.
