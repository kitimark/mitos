# CHECK: the P3-004 sketch (#665)

Result: **pass**. The two new modules type-check with **0 `sorry`**, every statement and fixture
is proved, and every new theorem uses only `propext`, `Quot.sound` and `Classical.choice`. The
check ran on core's own sources at `23f8268`, where `core/` is as at `1e56275`, the commit the
design was grounded on. Five Mathlib modules were stand-ins, because no Mathlib `.olean` was
reachable. The real `cd core && lake build` did not run here. It is the PR owner's first step
(see Not covered).

## Files

The sketch's files sit at their repository paths under `sketch/core/`. Copied over a checkout of
`main`, they are the whole change, except `statements.lock`, which the row's PR regenerates.

| Path | Lines | Change |
|---|---|---|
| `core/Mitos/Core/Spec/Run.lean` | 325 | new |
| `core/Mitos/Core/Spec.lean` | 10 | one line: `public import Mitos.Core.Spec.Run` |
| `core/Mitos/Proofs/Run.lean` | 42 | new |
| `core/Mitos/Proofs/README.md` | 1 | its one line, reworded to name `Run.lean` |

The probes are in `probe/`, the hand mutants' edits and the two witnesses in `mutants/`, and the
owner call's alternative in `alt-option-chain/`.

## The check project

- **Why a stand-in.** No Mathlib `.olean` is on this machine. The agent proxy refuses the Mathlib
  cache host, so `lake exe cache get` cannot run. The brief forbids building Mathlib from source,
  and nothing was routed around the refusal.
- **It is not in the repository.** A `lean-toolchain`, `lake-manifest.json` or `lakefile.toml`
  anywhere in the tree feeds CI's cache key (`hashFiles('**/lean-toolchain',
  '**/lake-manifest.json')`), `.github/scripts/install-toolchains.sh` and `bump-lean.sh`. So the
  project is described here and kept out.
- **How it is built.** A fresh directory holds:
  - `Mitos/` and `Challenge/` copied from `core/` at `23f8268`, with the sketch's files copied
    over them. `diff -r` against that copy is empty, so `Mitos.Impl.resolve`,
    `Mitos.Proofs.resolve_sound` and the Challenge are the repository's own.
  - `lean-toolchain` with `leanprover/lean4:v4.36.0`, the repository's pin, and a
    `lake-manifest.json` with no packages.
  - a `lakefile.toml` with core's three `lean_lib`s, their globs and
    `requiresModuleSystem = true`, plus one `lean_lib` named `Mathlib` with the glob `Mathlib.+`
    for the stand-ins.
  - the stand-ins below, under `Mathlib/`.

| Stand-in | Holds | Against the pinned source |
|---|---|---|
| `Data/Set/Operations.lean` | `Set` (a structure with ctor `ofPred`), its membership, `Set.InjOn`, `{x \| p}` | same shape as the lock's `ext` lines for `Set` |
| `Basic/ExistsUnique.lean` | `ExistsUnique`, `∃!`, `.intro`, `.unique` | same statements |
| `Data/List/Nodup.lean` | `List.Nodup.of_map`, `List.inj_on_of_nodup_map`; for the probe only, `List.nodup_flatMap` (with `List.Disjoint` unfolded) and `List.Nodup.map_on` | Mathlib's proofs for the first two; the last two are proved, and only `Proofs/Resolve/Nodup.lean` uses them |
| `Data/List/Defs.lean` | `List.pwFilter`, `List.dedup` | the same definitions as Batteries' `@[expose] def pwFilter` (a `foldr`) and Mathlib's `dedup := pwFilter (· ≠ ·)` |
| `Data/List/Dedup.lean` | `List.mem_dedup`, `List.nodup_dedup` | proved |

The five modules are exactly the ones core's existing files import. `Run.lean` and
`Proofs/Run.lean` import none of them. The compiled-code probe imports every core module, so
`Proofs/Resolve/Nodup.lean` has to build too, and it needs the two lemmas that only the probe run
adds.

## Command and result

```
cd <check project> && rm -rf .lake && \
  flock /tmp/mitos-lean-build.lock timeout 1500 \
  lake build Mitos.Core.Spec.Run Mitos.Core.Spec Mitos.Proofs.Run Challenge.Resolver
```

- The build exits 0 with `Build completed successfully (47 jobs)`. It took 6.6 s wall from an empty
  `.lake`, in one run on a shared machine, holding the build lock.
- The new modules took 793 ms (`Mitos.Core.Spec.Run`) and 638 ms (`Mitos.Proofs.Run`, whose time
  includes the two `decide` fixtures through `Impl.resolve`). `Mitos.Core.Spec` took 201 ms and
  `Challenge.Resolver` 284 ms.
- `lake build MitosCore MitosImpl`, every core module, exits 0 with 59 jobs.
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
| `Mitos.Run.graph_evidenced`, `graph_chain_facts_read` | `propext`, `Classical.choice`, `Quot.sound` |
| `Mitos.Run.Examples.admit_readings`, `graph_readings`, `forged_key_not_admitted`, `moved_fact_not_admitted`, `forged_chain_not_evidenced` | `propext`, `Classical.choice`, `Quot.sound` |
| `Mitos.Proofs.graph_evidenced_impl`, `graph_keeps_edges_impl` | `propext`, `Classical.choice`, `Quot.sound` |
| `Mitos.Proofs.graph_resolve_chain`, `graph_resolve_gap` | `propext`, `Classical.choice`, `Quot.sound` |

These are the standard axioms only, as exit criterion 2 asks of `graph_evidenced_impl`.

## Lock lines

`probe/Listed.lean` applies the rule of `MitosGate.Lock.nameListed` (declared by source, and not
internal) to the compiled module. It finds **51 new lines**, all in `Mitos.Run`:

- 24 for the structures. `Mark` and `Reading` each have an inductive, a ctor, their projections,
  `instDecidableEq…` and `instRepr…`, which gives 8 and 10 lines. `Evidence` gives 6.
- 5 for `admit`, `Admitted`, `chainOf`, `graph` and `EveryEdgeEvidenced`.
- 9 for the spec theorems: `admit_admitted`, `admit_accounts`, `admit_wellFormed`, `eq_admit_iff`,
  `chainOf_eq_some`, `graph_keeps_edges`, `graph_evidenced`, `graph_chain_facts_read` and
  `eq_graph_iff`.
- 13 in `Examples`: 8 defs (`needSdk`, `midChar`, `provSdk`, `readings`, `needFact`, `provFact`,
  `chainReadings`, `movedBind`) and 5 theorems.

`probe/ExtReach.lean` walks every declaration of the module, the private ones and the proofs
included. It reaches 194 `Init` constants, 84 core constants, and no Mathlib, Batteries or CSLib
constant. So there is **no `ext` line**. No existing line moves, because no existing spec file
changes except `Spec.lean`'s import list. The private helpers (`admitted_eq`, `of_find?_id`,
`find?_id`, `chainOf_derivation`, `chain_facts_mem`, `mem_graph` and `evidence_eq`) are internal
names, so none of them gets a line. `Proofs/Run.lean` is outside the lock's `Mitos.Core` prefix.
The real `lake exe mitos-gate lock` did not run.

## A small concrete run

`probe/Usage.lean` type-checks the rationale's call sites, the check-evidence one as
`Run.graph_chain_facts_read Proofs.resolve_sound`. Then it runs the compiled code with `#eval`:

```
[1]                    -- refused positions of Examples.readings (midChar)
[0, 2]                 -- ids of Run.admit Examples.readings
[(direct 0 2, web, sdk, [], [(0, web, a1, go.mod, 3, 3, sdk), (2, sdk, b2, go.mod, 7, 3, sdk)])]
[(bound 0 1 2, web, orders, [deploy], [(0, web, a, app.env, 0, 12, DATABASE_URL),
   (1, deploy, c, web.yaml, 0, 12, DATABASE_URL), (2, orders, d, service.yaml, 0, 9, orders-db)])]
[]                     -- refused positions of Examples.chainReadings
no field of Run.Mark has a default
```

Each line gives the edge key, the two repositories, `through`, and each chain fact's
`(id, repo, rev, path, start, len, key)`. These are the fields `graph.json` prints.

## Compiled code

- **`probe/CompiledCode.lean`** passes at the sketch: `compiled code is the kernel definition: 23
  core modules imported; 52 core constants walked from admit, chainOf and graph (1 recursion
  twins Lean wrote: [Mitos.splitBytes._unsafe_rec]); 47 toolchain or package constants at the
  boundary`.
  - It imports every module under `core/Mitos/`. Before it walks, it lists the `.lean` files
    under `Mitos/` and fails on one that is not an import. With a planted
    `Mitos/Impl/Extra.lean` it fails with `add an import for each core module, so a csimp theorem
    in it is seen: [Mitos.Impl.Extra]`. Run from a directory with no `Mitos/Core/Spec/Run.lean`,
    such as one with an empty `Mitos/`, it fails with `run this probe from core/: no
    Mitos/Core/Spec/Run.lean here`.
  - `splitBytes` is well-founded recursion, so Lean writes a `partial` twin for it. The twin is in
    the same module and has no source range. The probe allows that twin, as
    `MitosGate.WatchAudit.otherCode` does (`gate/MitosGate/Watch.lean:36-50`), and walks its body.
  - It has no check of its own for an `unsafe` or a `partial` constant. The kernel refuses a safe
    definition that uses either (`invalid declaration, it uses unsafe declaration 'u'` and
    `invalid declaration, safe declaration must not contain partial declaration
    'keepAll2._unsafe_rec'`, in the stand-in), so the walk meets a partial constant only as a
    recursion twin, which the twin check judges, and never an unsafe one. The two lines that the
    first sketch had for them stayed green under every case of the pin review, and they are gone.
- **`probe/Attach.lean`.** Lean refuses each attribute from an importing module:

  ```
  error: Cannot add attribute `[implemented_by]` to declaration `Mitos.Run.admit` because it is in an imported module
  error: Cannot add attribute `[extern]` to declaration `Mitos.Run.admit` because it is in an imported module
  error: Cannot add attribute `[init]` to declaration `Mitos.Run.admit` because it is in an imported module
  error: Cannot add attribute `[builtin_init]` to declaration `Mitos.Run.admit` because it is in an imported module
  ```

  A `csimp` theorem is accepted from any module, if it proves `@f = @g` (mutants `c2` to `c5`).
- **The grep** at the head prints no line (exit 1):

  ```
  grep -nE '@\[|attribute|init|partial|unsafe|opaque|macro|syntax|elab|run_cmd|#eval|meta ' \
    core/Mitos/Core/Spec/Run.lean core/Mitos/Proofs/Run.lean | grep -vE '^[^:]+:[0-9]+:@\[expose\] public section$'
  ```

  - The second `grep` drops a line only when its text is exactly `@[expose] public section`. The
    synthesized design's filter, `grep -v ':@\[expose\] public section$'`, also dropped
    `@[expose] public section -- :@[expose] public section` (mutant `grepbypass`). The anchored
    one prints it.
  - The first sketch's pattern also had `implemented_by`, `extern` and `csimp`. Each is an
    attribute, which a file applies only inside `@[...]` or with the `attribute` command, and a
    macro or a metaprogram that writes one is caught by its own word. So no edit is caught by one
    of the three alone, and no case could pin them. They are gone.
- **`probe/Usage.lean`** ends with a check that no field of `Run.Mark` has a default, and prints
  `no field of Run.Mark has a default`. With `scope : Scope := .runtime` (mutant `scope-default`)
  every theorem and fixture still holds, and the check fails with `Run.Mark.scope has a default
  Mitos.Run.Mark.scope._default, so a parser that skips the printed field still compiles`.

## Mutants

The mutants are hand-written edits, in `mutants/`. A file holds one or more blocks, split by a
`%%%%` line. A block is the old text, a `====` line and the new text, and the old text occurs once
in the file it edits: `Run.lean`, unless the table names another. A harness applies each mutant to
the check project's copy, runs these steps, and then restores the files. The baseline, with no
mutant applied, passes every step.

1. **Phase 1.** Build `Mitos.Core.Spec.Run` and `Mitos.Proofs.Run` with the mutant applied (for a
   mutant of another file, every core module), and list the declarations whose own proof fails.
2. **Phase 2.** Replace every theorem proof in `Run.lean` with `sorry`, then build
   `Mitos.Proofs.Run`. The two `decide` fixtures through `Impl.resolve` then run on the mutated
   definitions alone, so a failure in a spec theorem does not hide them.
3. **Witness.** For `l4` and `via`, elaborate `mutants/witness-<name>.lean` on phase 2's build.
   It proves that the forged chain of `forged_chain_not_evidenced` is evidence under the mutant,
   so the fixture's statement is false there, not only its proof. Neither witness elaborates on
   the sketch itself, where the fixture proves the opposite.
4. Run the grep.
5. Build every core module and run the compiled-code probe. Where that build fails, the theorem
   proofs of `Run.lean`, and then of `Proofs/Run.lean`, are replaced with `sorry` first.
6. For the cases of the next section, run each variant of the probe with one check deleted, and
   each variant of the grep with one word, the filter's anchor or a file dropped.

| Mutant | Edit (`Run.lean` unless noted) | Spec theorems and fixtures that refuse it | Fixtures through `Impl.resolve` that refuse it | grep | probe |
|---|---|---|---|---|---|
| `n1` | dense ids: number the readings after dropping the refused ones | `admit_admitted`, `admit_accounts`, `admit_readings` | `graph_resolve_gap` | none | pass |
| `n3` | `chainOf` takes the facts at positions `fs[r]?`, `fs[p]?` (direct case), not by id | `chainOf_eq_some` | `graph_resolve_gap` | none | pass |
| `n4′` | `graph` also drops the bound edges, which have chains | `graph_keeps_edges`; `mem_graph`, proof only | `graph_resolve_chain` | none | pass |
| `n6` | `chainOf` swaps the binding and the provision of a bound chain | `chainOf_eq_some` | `graph_resolve_chain` | none | pass |
| `n7` | every fact gets id 0 | `admit_admitted`, `admit_accounts`, `admit_readings` | `graph_resolve_chain`, `graph_resolve_gap` | none | pass |
| `r1` | reorder: `admit` reverses its output | `admit_accounts`, `admit_readings`; `admit_admitted`, proof only | `graph_resolve_chain`, `graph_resolve_gap` | none | pass |
| `r2` | reorder: `graph` reverses the edges | `graph_keeps_edges`; `mem_graph`, proof only | none (each fixture has one edge) | none | pass |
| `l4` | `EveryEdgeEvidenced` drops its `Admitted` conjunct | `forged_chain_not_evidenced` (`witness-l4.lean` proves its negation); `graph_evidenced`, `graph_chain_facts_read` and `graph_readings`, proof only | none | none | pass |
| `via` | `EveryEdgeEvidenced` applies `Admitted` to `[requirement, provision]` only | `forged_chain_not_evidenced` (`witness-via.lean` proves its negation); `graph_evidenced` and `graph_chain_facts_read`, proof only | none | none | pass |
| `c1` | `@[implemented_by admitNothing]` on `admit`, with `admitNothing _ := []` | none | none | line 30 | refused: `Mitos.Run.admit: implemented_by Mitos.Run.admitNothing` |
| `c2` | in `Impl/Resolve.lean`, a module `run/` imports: `admitAlias` with `@[implemented_by admitNothing]`, and `@[csimp] theorem : @Run.admit = @admitAlias := rfl` | none | none | none | refused: `Mitos.Run.admit: csimp Mitos.Impl.admit_eq_admitAlias replaces it with Mitos.Impl.admitAlias` |
| `c3` | the edit of `c2`, in `Impl/Impact.lean`, which `run/` does not import | none | none | none | refused, as `c2`; the synthesized design's probe, which imported `Mitos.Core.Spec`, `Mitos.Impl.Resolve` and `Mitos.Proofs.Run` only, passed it |
| `c4` | in `Impl/Impact.lean`: `textAlias` with `@[implemented_by textNothing]`, and `@[csimp] theorem : @Span.text = @textAlias := rfl` | none | none | none | refused: `Mitos.Span.text: csimp Mitos.Impl.text_eq_textAlias replaces it with Mitos.Impl.textAlias` |
| `c5` | in `Impl/Impact.lean`: the same swap of `Run.graph` | none | none | none | refused: `Mitos.Run.graph: csimp Mitos.Impl.graph_eq_graphAlias replaces it with Mitos.Impl.graphAlias` |
| `c6` | in `Core/Fact.lean`: `@[extern "mitos_span_text"]` on `Span.text` | none | none | none | refused: `Mitos.Span.text: extern` |
| `c7` | `@[init initZero] def zeroLen : Nat := 0`, and `admit` gives the id `i + zeroLen` | `admit_accounts`, proof only | none | lines 26, 28 | refused: `Mitos.Run.zeroLen: init` |
| `c8` | `partial def keepAll`, the identity on lists, and `admit` returns `keepAll` of its list | `admit_admitted`, `admit_accounts`, `admit_readings`: the kernel cannot unfold `keepAll` | `graph_resolve_chain`, `graph_resolve_gap`, for the same reason | line 26 | refused: `Mitos.Run.keepAll: compiled twin Mitos.Run.keepAll._unsafe_rec that is not the one Lean writes for a safe recursive definition` |
| `grepbypass` | line 5 becomes `@[expose] public section -- :@[expose] public section` | none | none | line 5 | pass |
| `scope-default` | `scope : Scope := .runtime` in `Mark` | none | none | none | pass; `probe/Usage.lean` refuses it (Compiled code) |
| `g-*`, 12 files | one line before `end Mitos.Run` (`g-proofs`: a `csimp` theorem before `end Mitos.Proofs`) | not run | not run | its line | not run |

Reading the table:

- **First refusers only.** When a theorem fails, Lean keeps it with `sorry` and goes on, so a
  theorem whose proof only cites a failed one still elaborates. The table therefore lists the
  first theorems whose own proofs fail. `eq_admit_iff` cites them and is also false on `n1`,
  `n7` and `r1`. `eq_graph_iff` is also false on `n3`, `n4′`, `n6` and `r2`.
- **Proof only.** The marked theorem still holds on the mutant, and only its proof script, which
  follows the definition's shape, fails. On `r1`, `n4′` and `r2`, `Admitted` and `mem_graph` are
  about membership, which reordering or dropping keeps. On `l4` and `via`, `graph_evidenced`
  states less than before, and `graph_chain_facts_read` does not mention `EveryEdgeEvidenced`.
  On `c7`, `zeroLen` is `0` to the kernel.
- **Every semantic mutant is refused by a theorem that is false on it.** `r2` is refused by
  `graph_keeps_edges` alone, because no fixture has two edges. `l4` and `via` are refused by
  `forged_chain_not_evidenced` alone. Its chain is bound, and only its binding is not admitted,
  so a check of the two ends passes it. The probe passes every semantic mutant: none of them
  changes compiled code apart from the kernel definition.
- **`c1` to `c6` pass every theorem and fixture**, because those read the kernel definition.
  Under `c2`, `probe/Usage.lean` prints `[]` for the ids of `admit Examples.readings`, `[0, 1, 2]`
  for its refused positions and `[]` for both graphs. That is what the runner would print. The
  grep misses `c2` to `c6` because the edit is in another file. Only the probe refuses them.

## Which case pins which check

Each row deletes or weakens one part of a check and names the cases that the weakened check lets
through, while the check as written refuses them. Two cases are not edit files: `extra` plants
`Mitos/Impl/Extra.lean`, which holds `module`, and `emptyMitos` runs the probe from a directory
that holds only an empty `Mitos/`. `c4` to `c8`, `scope-default`, `emptyMitos` and the `g-*`
plants were added by the local review, to pin the parts that no earlier case reached.

`probe/CompiledCode.lean` (one run of each variant on each case):

| Part (line) | Weakened | Lets through |
|---|---|---|
| run from `core/` (33-34) | deleted | `emptyMitos`: run from a directory that holds an empty `Mitos/`, it imports no file's module, lists none, and passes with `0 core modules imported` |
| every module imported (38-40) | the failure deleted | `extra`: a planted `Mitos/Impl/Extra.lean` |
| core constants only (41-42) | narrowed to the module root `Mitos.Run`, which no module has | `c1` to `c8` |
| the roots (44) | `admit` dropped | `c1` to `c4`, `c6` to `c8` |
| | `graph` dropped | `c5` |
| | `chainOf` dropped | none: `graph`'s value names `chainOf`, so the walk still reaches it |
| `csimp` (55-57) | deleted | `c2` to `c5` |
| | `core e.thmName` negated | none, but the sketch itself fails: `List.filterMap: csimp List.filterMap_eq_filterMapTR replaces it with List.filterMapTR` |
| `implemented_by` (61) | deleted | `c1` |
| `extern` (62) | deleted | `c6` |
| `init` (63) | deleted | `c7` |
| the twin's owner is a safe definition (68) | `true` | `c8` |
| a twin that fails the test is reported (73) | deleted | `c8` |
| the twin is `partial`, has no source range, sits in its owner's module (66-67) | each `true` | none. A case needs a twin that fails one test and passes the other three. Lean writes its twin with all three, and a hand-written `partial def` is an opaque constant with a source range, so it fails two. Each test is a second guard on the others, as in `MitosGate.WatchAudit.otherCode` |
| the twin's body is walked (71) | deleted | none: the twin's body names the constants of its owner's value, so the sketch walks 51 constants instead of 52 and no case changes |
| the walk of types and values (74-75) | values dropped, or both | `c4`, `c6`, `c7`, `c8` |
| the failure when anything is reported (76-77) | `unless true` | `c1` to `c8` |

The grep:

| Part | Weakened | Lets through |
|---|---|---|
| `@\[` | dropped | `c1`, `g-proofs`, `grepbypass` |
| `attribute`, `init`, `partial`, `unsafe`, `opaque`, `macro`, `syntax`, `elab`, `run_cmd`, `#eval`, `meta ` | one dropped | its plant, and only it: `g-attribute`, `g-initialize`, `g-partial`, `g-unsafe`, `g-opaque`, `g-macro`, `g-syntax`, `g-elab`, `g-run_cmd`, `g-eval`, `g-meta` |
| the filter's `$` or its `^[^:]+:[0-9]+:` | dropped | `grepbypass` |
| either file | dropped | none, but the sketch itself fails: with one file, `grep -n` prints no file name, the filter misses the `@[expose] public section` line, and the grep prints it |

## B's alternative, measured (`alt-option-chain/`)

B's shape for `graph` was applied to this sketch: a `map` that keeps every edge, with
`Evidence.chain : Option Chain`. `alt-option-chain/*.diff` holds the two diffs. They are labelled
`a/core/...` and `b/core/...`, and `git apply` applies them to the sketch's two files placed at
`core/`.

- It builds with 0 `sorry`, and every theorem uses only the standard axioms.
- The lock lists the same **51** names (`probe/Listed.lean` on both). `probe/Digest.lean` hashes
  each listed name's type, and its value when it is a definition. On both builds, the type or
  value of 9 names differs: `Evidence.mk`, `Evidence.chain`, `graph`, `EveryEdgeEvidenced`,
  `graph_keeps_edges`, `graph_chain_facts_read`, `eq_graph_iff`, `Examples.graph_readings` and
  `Examples.forged_chain_not_evidenced`. The real lock's digest did not run.
- `Run.lean` has 328 lines instead of 325. `graph_keeps_edges` becomes a one-line `simp only` with
  no hypotheses, and a private `chain_of_mem_graph` is added.
- `eq_graph_iff` loses its hypotheses: `g = graph R fs ↔ g.map (·.edge) = (R fs).edges ∧ ∀ x ∈ g,
  x.chain = chainOf fs x.edge.key`.
- `EveryEdgeEvidenced` gains `∃ c, x.chain = some c ∧`, and `graph_chain_facts_read` gains
  `∀ c, x.chain = some c →`.
- The diff changes 85 lines of `Run.lean` (41 removed, 44 added) and 8 of `Proofs/Run.lean`
  (4 removed, 4 added), by `git apply --numstat`.

`OWNER-CALLS.md`, call 1, uses these numbers.

## Not covered (the PR owner's first steps)

- **The real build against Mathlib at `fc4f59e`.** That is `cd core && lake exe cache get && lake
  build`. The stand-ins hold only what core's other files need. The risks are a tactic
  difference and instance resolution under Mathlib. Every `simp` in the sketch is `simp only` with
  a listed set. `Run.lean` names no Mathlib constant, in a statement or in a proof
  (`probe/ExtReach.lean`).
- **Checks that need the real build**, none of which ran:
  - `cd core && lake check`
  - `lake exe mitos-gate lock` and `lock --check`
  - `cd core && lake comparator --paranoid`
  - `lake test` (`LockMeaning`)
  - `lake exe mitos-gate imports`
  - `lake --dir eval/mutants exe mitos-mutants --prepare <dir>`
  - `.github/scripts/accept-plugins.sh --record`
  - the cheat corpus
- **Replay of the spec fixtures under `--paranoid`.** Whether the comparator replays them depends
  on what it exports. No spec fixture compares a `String` built from the non-ASCII file, and the
  `decide` fixtures in `Proofs/Run.lean` use ASCII text only. The comparator's solution module
  does not import `Proofs/Run.lean`.
- **The compiled-code probe against real Mathlib.** In the stand-in, `Proofs/Resolve/Nodup.lean`
  builds against two stand-in lemmas, not Mathlib's.
