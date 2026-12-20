# Proof libraries: what they cost, what they save, and what the owner ruled

**Report for [#342](https://github.com/kitimark/mitos/issues/342) (GA-R1), written under [#1330](https://github.com/kitimark/mitos/issues/1330) · 20 December 2026 · pins read at `main` [d4dc247](https://github.com/kitimark/mitos/commit/d4dc247)**

Each claim carries one tag. **Measured** means someone ran it, and the source issue says who, where
and how often. **Read** means it was read in code, docs or an issue. **Inferred** means it was
reasoned from those. A number from one run says so. The rules themselves live in
[`docs/process.md`, Libraries](../docs/process.md#libraries), not here. This report keeps the
evidence and the order of the rulings.

## The question

The owner asked why every Mitos proof was hand-written on Lean core and `Std`, and whether
Mathlib, CSLib or Batteries would help ([#372](https://github.com/kitimark/mitos/issues/372),
question 3). The owner wanted to reuse proved code and theorems, because a widely used library can
be more trustworthy than proofs written by hand. #342 measured what that would cost and save so
that the owner could pick with numbers.

## The trust argument

- Lean's kernel checks our proofs and a library's proofs the same way. A library lemma in a proof
  gives shorter code, not a more trusted result. (read: #342, Why)
- Comparator already re-checks every library declaration a proof uses. In the pilot that was 38
  more declarations (2,063 to 2,101). (measured, 1 run)
- The trust gain is in definitions, not proofs. A standard, widely reviewed definition such as
  `Relation.ReflTransGen` or `Set.InjOn` in the spec is less likely to be subtly wrong than a
  hand-written one. That was option (b). (inferred: #342, Why)
- A library's tactics run while a file elaborates. The kernel, axiom and comparator checks still
  apply to the proof terms they produce, and the core permits only the axioms in
  `core/comparator.json`. (read: `docs/process.md`, Libraries)

## The pilot (16 Nov)

Setup: `main` at 893a4cd, Lean v4.35.0, Mathlib `v4.35.0` (56a0058), 4 cores, 15 GB RAM. Other
agents ran Lean builds on the same machine (load average 1 at the start, 6 to 9 later), so the
times are rough. Nothing was pushed. Source: the pilot comment on #342, "Mathlib pilot: what it
costs and what it saves".

### Costs

| What | Without Mathlib | With Mathlib | Runs | Kind |
|---|---|---|---|---|
| Packages in `core/lake-manifest.json` | 0 | 9 | 1 | measured |
| Lake manifests that change | none | 6 (the pilot said 5; `eval/diff` requires `examples/acme`, which requires core) | – | read |
| `core/.lake` on disk, with `cache get` | 4.2 MB | 7.3 GB (Mathlib's build alone 6.7 GB) | 1 | measured |
| Only the imported modules, built from source | none | 282 s, 513 oleans, 815 MB, 206 MB compressed | 1, under load | measured |
| `lake update mathlib` in core | none | 124 s; 455 MB download plus about 200 MB of git sources | 1 | measured |
| Core cold build (dependencies built) | 5.0 to 5.1 s, 22 jobs | 9.1 to 10.3 s, 528 jobs | 3 each | measured |
| Core warm build | 0.18 s | 1.17 to 1.27 s | 1 / 2 | measured |
| `cd core && lake check` | 137 s | (a) 258 s; (b) 269 s | 1 each, under load | measured |
| `cd core && lake comparator --paranoid` | 9.6 s, 2,063 declarations | (a) 14.2 s, 2,101; (b) 17.9 s, 2,096 | 1 each | measured |
| `lake exe mitos-gate lock --check` | 3.8 s, pass | (a) 6.4 s, pass; (b) fail, 17.9 to 20.2 s | 1 / 1 / 3 | measured |
| Import closure of `Mitos.Core` | 663 modules, 66,583 constants | (a) unchanged; (b) 2,090 modules, 195,445 constants | 1 | measured |
| `mitos-gate accept --paranoid` on ToyRequire | pass | (a) pass, 138 s; (b) rejected at gate 2, 5.7 s | 1 each | measured |
| CI cache entry | 65 MB | about 0.4 GB with only the imported modules; about 4.1 GB with `cache get` | – | inferred from `ci.yml` and the sizes above |

The pilot also found that the nightly mutation runner copied core, manifest included, into a fresh
folder for each of up to about 130 runs, so each copy would have cloned and built Mathlib
(inferred, not measured). #382 fixed that before the pin landed.

Item 1 of #342's Build, a Batteries cold build over 3 runs, was skipped on purpose: option a-lite
(Batteries only) had no core site that it shortened, so the number would decide nothing.

### Gains

| Site | Lines before → after | Library needed | Kind |
|---|---|---|---|
| `Proofs/Resolve/Nodup.lean` `resolve_edges_nodup` | 31 → 15 | Mathlib | measured |
| `Core/Graph.lean` `WellFormed.eq_of_id` (spec) | 14 → 3 | Mathlib | measured |
| `gate/MitosGate/RunLog.lean` own `Subperm` | 33 → 0 | Batteries is enough | measured |
| `Proofs/Impact.lean` `affects_closed` | 6 → 7, plus a 16-line bridge | `TransGen` is in Lean core; only `ReflTransGen` is Mathlib | measured |

All four compiled, and every `#print axioms` stayed inside `propext`, `Quot.sound` and
`Classical.choice`. Only one site shrank by 20 lines or more, and Batteries was enough for it.
(measured)

### Blockers the pilot found, and what fixed them

| Blocker | Fixed by | Kind |
|---|---|---|
| `mitos-gate imports` walked into `core/.lake` (35,835 violations) | #377 | read |
| Every workspace that requires core needs the new manifest entries | #380 (6 manifests), later #928 (7, with `run/`) | read |
| The lock hashed hygienic binder names, so Mathlib in the spec changed 19 of 206 lines with no change in meaning | #389 (canonical, alpha-equivalent digests), #390 (the lock walks into packages) | read |
| The judging directory had no packages, so plugin judging failed at gate 2 | #391 (plugin surface), then #919 (the judging directory holds the pinned packages) | read |
| A manifest-only `rev` change makes `lake build` check out and build the new commit, and a manifest `url` and `rev` edit repoints the clone (item 6, 1 run each, Lean v4.35.0, Lake 5.0.0, toy package) | #368: the lake manifests are trust infrastructure | measured, then read |

## The rulings, in order

1. **16 Nov: (b), including (a).** In chat, recorded on #342: "Mathlib's definitions and theorems
   are reused in core proofs (option a) and in the spec (option b), because a widely used library
   is more trustworthy than hand-written definitions." The recommendation before the pick was (c),
   not now, and it was not taken. The (b) plan became ML-B0 to ML-B7 (#388 to #395). All but
   ML-B7 (#395, optional, on its trigger) are closed. ML-B5 (#393, PR #470) put the first Mathlib
   import into the spec, and ML-B6 (#394) the first spec statement on a Mathlib definition,
   `WellFormed.injOn` on `Set.InjOn`. Plugins were kept off Mathlib by structure at the time (item
   4, default no). (read)
2. **28 Nov: Mathlib by default, everywhere, gate included.** In chat, recorded on #369: every
   agent that touches Lean source uses Mathlib by default and does not hand-write a proof Mathlib
   already has. Asked where, the owner picked "everywhere, gate included" over "spec, Proofs and
   Impl" and "spec and Proofs only". The owner added: when work touches existing Lean source that
   Mathlib applies to, consider refactoring it to Mathlib first. This reversed the gate's "no
   other library now" ruling and the 5-site Batteries trigger. (read; #369 records the ruling,
   not the owner's exact words)
3. **8 Dec: any pinned library in every layer.** The owner, verbatim: "i'd like to treat we can
   use any library likes Mathlib, CSLib, Batteries and any related libs into everywhere of this
   mitos source code. i'd not to strict them likes this." #928 made every layer of the import
   table take every pinned library (`Imports.libraries_everywhere`), removed the checks whose only
   job was to keep a layer off a library, and pinned CSLib `v4.36.0`. #919 then gave the judging
   directory the pinned packages, so a judged plugin or model may import a library too. This
   supersedes the plugin default of ruling 1. (read)
4. **11 Dec: libraries serve the correctness of shipped code.** Recorded in #1106: libraries are
   for the correctness of shipped code first and proof length second. A decision in `gate/`,
   `eval/`, `run/` or a model is a pure function with a theorem, proved against a library's model
   where one fits; the IO driver around it stays thin. A new or changed decision function with no
   theorem, property test or glue line blocks its PR. #1107 tracks the verified cores. (read)

The per-package options (a), (b), (c) and a-lite, and their revisit triggers, no longer apply
after ruling 3. (read: #369, item 1)

## Later numbers (#475)

Measured on #470 (ML-B5), when Mathlib entered `Mitos.Core.Graph`:

| What | Before | After | Runs | Kind |
|---|---|---|---|---|
| Import closure of `Mitos.Core.Spec` | 664 modules, 66,583 constants | 2,091 modules, 195,445 constants | 1 | measured |
| One `mitos-gate lock` call, locally | 3.1 to 3.4 s | 9.6 to 12.0 s | 3 / 6 | measured |
| CI `checks` job, cold PR run | 875 s on `main` | hit its 20-minute limit once at `5338f5f`, then 739 s at `efdfebb` | 1 each | measured |

These differ from the pilot for stated reasons. The pilot counted the closure of `Mitos.Core`
(663 modules, 2,090 with Mathlib); #475 counts `Mitos.Core.Spec` after ML-B3 moved the resolver
spec there, and the spec had one more module by then. The constant counts match the pilot. (inferred
from #391 and the two counts) The lock time is higher than the pilot's 6.4 s for (a) because (b)
put Mathlib into the spec closure that the lock loads; the pilot measured 17.9 to 20.2 s for (b),
under load. (inferred)

Since then #902 retired the `checks` job: `build` and each lane now have 30 minutes, and the
slowest gate-tests shard sets the wall clock. So the 875 s and 739 s figures have no current
counterpart. #475 stays open for the CI time budget, the nightly mutants dispatch, which was not
run, and link time and binary size for any verified core linked into `eval/*`, `run/` or `gate/`.
(read)

## The pins now

At `main` d4dc247 (read):

- Lean `v4.36.0` in the root `lean-toolchain`; Mathlib `v4.36.0` (fc4f59e5) and CSLib `v4.36.0`
  (22b39634) required in `core/lakefile.toml`. The pilot's Mathlib was `v4.35.0`; the toolchain
  bump moved it.
- The root `lake-manifest.json` lists 10 git packages: the pilot's 9 and CSLib (#928).
- 7 lake manifests: the pilot's 6 and `run/`.
- Lean files outside `eval/cheats/` that import a library: Mathlib in 13 (5 under `core/Mitos`,
  `core/MitosTable.lean`, 2 under `gate/MitosGate`, 2 under `run/MitosRun`, and one each in
  `eval/mutants`, `examples/acme` and `gate-test`); Batteries in 4; CSLib in 2
  (`gate/MitosGate/Parallel.lean` imports `Cslib.Foundations.Control.Monad.Free`, and
  `gate-test/LintLibraries.lean`); Aesop and Plausible only in `gate-test/LintLibraries.lean`;
  `Std.Do` in none.

**The toolchain tuple.** One Lean release is linked into one build, so these move in one PR: the
root `lean-toolchain` and that of every workspace that requires core; the Mathlib and CSLib revs
in `core/lakefile.toml` and in all 7 manifests; and the vendored L4YAML under `gate/vendor/`,
which must build on the new Lean or have its pin moved. `.github/scripts/bump-lean.sh` makes the
bump, and since #1196 it moves CSLib's tag with Mathlib's (#927). The owner merges it
(#368). (read) The next bump is #1329, to `v4.37.1`.

## CSLib

- **Before the pin.** #372 answered no: CSLib needs Mathlib, was one toolchain ahead, and covers
  automata, lambda calculus and machines rather than strings, YAML, JSON or merge rules. That was a
  second-hand web read. (read)
- **Phase 3 rows (#953).** Checked against CSLib 22b39634, Mathlib fc4f59e5 and Batteries b4b25a38
  at `main` 9a912d1, by reading declaration names, with nothing compiled. CSLib's automata decide
  language membership with no positions or tokenizing, and its chain relations are for paths of any
  length, while a Mitos chain is a fixed record of at most 3 facts. The only small reuse was
  `RegularExpression.mem_sum_matches'`. The reuse was in Init, Batteries and Mathlib. (read)
- **The whole repository (#953, 8 Dec).** CSLib replaced no existing Mitos definition or proof.
  Sites checked and rejected: the `Cheats.lean` scheduler `Reach`, `affects_closed` (about 3
  lines), the `Surface.lean` fuel walk and GoMod's mode machine. Any CSLib import pulls
  `Mathlib.Tactic.Common` through `Cslib.Init`, so an import is a build-cost decision. (read)
- **Watch replay (#788).** The one real use found: Watch replay as an LTS simulation
  (`FLTS.toLTS_mtr`, `LTS.mapHom_mTr`, `LTS.IsSimulationMap.sim_trace`). A scratch proof compiled
  at `aaa75b1` with axioms `propext`, `Classical.choice` and `Quot.sound`. It was never merged: #1144
  removed the Lean watcher, and #788 closed as stale on 14 Dec. (measured in scratch, then read)
- **Reframed on 11 Dec.** "Nothing to adopt" answered which lemmas shorten proofs. Under ruling 4
  the question is which library model a shipped decision can be proved against (#1107). (read)

**When to look again.** At each toolchain bump, starting with #1329 (`v4.37.1`): #953 named CSLib's
`SubsequentialTransducer` (leanprover/cslib#1266), Unicode classes and any lexer framework.
#1331 checks Std.Do, Plausible and Aesop at the pins, and #1332 lists what each Phase 4 row can
reuse. (read)

## Where the rules live now

- `docs/process.md`, Libraries: any pinned library anywhere, the purpose statement of 11 Dec, the
  decision-function rule, and that a new pin is a manifest change the owner merges.
- `gate/MitosGate/Imports.lean` (`libraryRoots`, `libraries_everywhere`) and
  `lake exe mitos-gate imports --policy`: every layer takes every pinned library.
- `.claude/skills/kitimark-mode/SKILL.md`, Lean first and Rounds: a decision with no theorem,
  property test or glue line blocks.

**Revisit trigger.** The pilot's trigger (5 core proof sites each shrinking by at least 20 lines)
and the per-package options retired with ruling 3; no per-package trigger remains. The questions
that stay open are about cost and coverage, not permission: #475 for CI time, link time and binary
size, #1107 for which shipped decisions get a library-backed theorem, and the toolchain bump for
CSLib. (read)
