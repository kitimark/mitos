# Phase 3: agent-written extractors on real repos

**Goal:** an agent writes a plugin for a model the owner reviewed, inside a sandbox. Only the full
gate accepts it: gates 0 to 7 by machine, and gate 8 as the owner's review of the model. Mitos then
runs every accepted plugin on pinned real repositories, through one sandboxed worker, and prints a
graph. Every edge carries its chain of facts, and every fact names its repository, commit, path,
byte span and text. Three new conventions are the pilot, and what their authors needed becomes the
requirement list for the Phase 4 rule DSL.

The draft and its decisions are in [#610](https://github.com/kitimark/mitos/issues/610). Names
marked *(new)* do not exist on `main` yet. Facts about the repository were read at `main` 9565fa8,
and issue and PR states over REST on 28 Nov at 19:10 UTC. The 7 Dec edits (the rulings, ML-C8
and #658) were read at `main` 48c5dfc, with issue states over REST on 7 Dec at 13:33 UTC: #650,
#656 and #703 closed; #651, #658, #659 and #704 to #707 open; the pin in `core/lake-manifest.json`
at v4.36.0.

**P3-001 cache scope after the Land writer retirement.** The inventory below records the
planning revision. Exclude the retired `land.yml` cache step and `LandPins.lean` from every
P3-001 path list and dependency. The shared setup action owns the remaining cache blocks,
and `.github/scripts/cache-key.test.sh` checks their manifest inputs and cached paths.
P3-001 still owns its `gate/lake-no-cache-check.py` change and retains its gate-lane dependency.

**Exit criteria**

1. **Gates 0 to 7.** `.github/scripts/accept-plugins.sh --record` accepts every record in
   `examples/acme/accepted/` through gates 0 to 7 with `--paranoid`, one CI job per record. In the
   `cheat-shard` jobs, `mitos-gate cheats --shard k/3` gives each new gate 7 case the verdict of its
   `expect` (`ci.yml:541-548`), and `prove` aggregates the shard logs (`:601-611`).
2. **The run spec.** `cd core && lake check` and `lake exe mitos-gate lock --check` pass with
   `core/Mitos/Core/Spec/Run.lean` *(new)*, and `Mitos.Proofs.graph_evidenced_impl` *(new)* has
   standard axioms only. `lake comparator --paranoid` passes with the Challenge unchanged.
3. **The graph.** `lake --dir run exe mitos-run graph --repos run/repos.tsv --out <dir>` *(new)*
   exits 0 on the 13 repositories of `eval/diff/pins.tsv`, each at the commit of its pinned
   version. Counting only edges whose two facts sit in the `go.mod` files of the pinned modules,
   the files vendored as `module.mod` in `eval/diff/cases/` (for gopls that is `gopls/go.mod`, not
   the repository's root `go.mod`), its repo-level edges are exactly these 20 (4 from
   `// indirect` requires): argo-cd to cobra, go-redis, grpc and kubernetes; etcd to cobra, grpc
   and zap; gh-cli to cobra and grpc; kubernetes to cobra, grpc and zap; prometheus to grpc and
   zap; tailscale to cobra, prometheus and zap; traefik to go-redis, grpc and zap. The run reads
   whole repositories, so it also reads other `go.mod` files, such as the root `go.mod` of
   golang/tools, which six pinned modules require. Those edges are printed and are outside this
   count. `run/check-evidence.sh` *(new)* finds 0 mismatches over every span. The
   PR gives wall time and peak memory over 3 runs. `run/test.sh` *(new)* passes in CI: on a fixture
   git repository it prints the expected graph, and with one byte changed in an accepted plugin
   `mitos-run` exits 2 and names the plugin.
4. **The pilot.** The models `GoImport`, `GhaUses` and `GoEnv` *(new)* merged with `spec-approved`.
   At least two of their plugins are on `main` and pass gates 0 to 7, and the third ends in a run
   log as `merged`, `stuck` or `counterexample`. Each author did not write its model, started
   after it merged, and built only through `gate/author-sandbox.sh` *(new)*, as its run log says.
   An agent merged each plugin PR after an independent PASS. `gate/sandbox-test.sh` *(new)* passes
   in CI: a probe build is stopped when it opens a socket in a family that a network namespace
   scopes, writes outside its record folder and its scratch directory, reads the caller's
   environment, loops, or passes its per-process memory limit.
5. **A model bug through gate 7.** With #694's change to the GoMod model reverted and no triage
   line, gate 7 rejects GoMod on case `rsc-quote` (#328). With `main`'s model, gate 7 accepts it.
   Both CI runs are linked in P3-009's issue. Each gap a pilot finds is a model issue.
6. **Run logs.** `ops/runs/` holds one record per author attempt, at least 3, with `iterations`
   (its `accept` runs), `wall_min`, an `outcome`, and a `tokens` that is not `null`: the output
   plus cache-read total of `.claude/scripts/usage-sum.sh` over its journals.
7. **CI time.** `checks` and each accept job finish within their `timeout-minutes` on 5
   consecutive runs of `main` (`gh run list --workflow ci.yml --branch main --limit 5`).
8. **Libraries on record.** `grep -L '^library:' tasks/P3-*.md` prints nothing.
   `reports/phase-3-pilot.md` *(new)* gives per convention the iterations, wall time, tokens, the
   gate of each failed `accept` run and each proof site where a library was used or would have been,
   and ends with the requirement list for the rule DSL.

## Before Phase 3 starts

Rows that touch `core/` or `gate/` start after item 1: P3-001 (it edits
`gate/MitosGate/Workflow/LandPins.lean`), P3-002, P3-003 and P3-004 wait for it themselves, and the
other gate rows follow them. P3-004 also waits for items 2 and 3, because one core PR merges at a
time, and the author rows start after item 2 through P3-004 and P3-007. P3-008 touches neither
`core/` nor `gate/`, so it starts when this plan merges.

1. **The Phase 2 review and close** (`docs/process.md`, Phase review). The nightly of 28 Nov passed
   (run at 00fae4d). Of P2-000 to P2-012 the only open row is P2-011 (#147), which sits in the CI
   and toolchain milestone. P2-014 to P2-029 (#563 to #578) are open rows of `plan/phase-2.md` too:
   the Watch track, in its own milestone with no Phase 2 exit criteria (P2-013, #562, is closed).
   The Phase 2 milestone itself has 14 open issues: 13 follow-up lists and #328, which #694
   closes.
2. **#282's spec PR, #641.** The owner answered
   [`282 yes`](https://github.com/kitimark/mitos/issues/282#issuecomment-7241870714) on 28 Nov at
   15:57 UTC. The [record](https://github.com/kitimark/mitos/issues/282#issuecomment-7241804767)
   before it says a PR owner opens a spec PR in `core/Mitos/Core/Obligations.lean`, with a cheat
   case that reorders or repeats facts. It is PR #641, open since 17:15 UTC on 28 Nov and labelled
   `spec-approved`, and it is not a Phase 3 row. It waits for the owner's merge, as does #638
   (item 3), and one core PR merges at a time, so the two hold the core lane in either order
   (the second to merge rebases and regenerates `statements.lock`). #595 step 1 and P3-004 wait for
   both. So every author starts after it, and every pilot plugin proves the new obligation from its
   first line.
3. **Refactor first on the core lane** (the owner's rule 2, below). P3-004 builds on
   `WellFormed.eq_of_id` (`core/Mitos/Core/Graph.lean:70`) and `derivations_key_inj`
   (`core/Mitos/Core/Spec/Derivations.lean:57`). #394, open as PR #638 since 16:50 UTC and labelled
   `spec-approved`, replaces the first with `WellFormed.injOn` on `Set.InjOn`, and `WellFormed`
   stays `Nodup` (`Graph.lean:68`). #595 step 2 restates the second on `Set.InjOn`, after step 1 in
   #595's order. So P3-004 waits for #394, then #595 steps 1 and 2. Steps 3 and 4 are not needed.
4. **#147.** Its toolchain bump re-records every plugin. It never lands between two core PRs, and
   never between a model row and its author row.

No other PR is a prerequisite. An open PR that touches no core file can merge during the phase.

## Scope decisions

- **D1, option C (the owner, 28 Nov,
  [recorded on #610](https://github.com/kitimark/mitos/issues/610#issuecomment-7240838251)).**
  Agent-written extractors on real repositories. JSON and the store stay deferred. This is the
  owner's only scope decision. Every choice below is the root's default, with its reason.
- **D2, the rule DSL (#610; the root's default, not yet answered by the owner).** This phase gives
  the DSL a requirement list and no design: exit criterion 8 and P3-017. Its design and its build
  are Phase 4. #610 recommended design only, and this plan narrows that to the list, because the
  pilot is the measurement, and a design written before the three pilots end would rest on guesses
  (question 11).
- **CI first.** P3-001 gives each record its own accept job, outside `checks`, before gate 7 adds
  time to each accept (in the runs #475 names, `checks` took 739 s and 875 s and once hit its
  20-minute limit). It also adds the `run/` project's toolchain and manifest to the 8 Lean cache
  blocks (7 since #690, and a restore-only block in the setup action for a job that must not
  save), which must hash every tracked one (`.github/scripts/cache-key.test.sh`, run at
  `ci.yml:177`), and to the workspace lists of `bump-lean.sh` (`:223-227`, `:278-283`,
  `:341-344`). The `key` and `restore-keys` text of `land.yml`'s cache step is pinned a second time
  in `gate/MitosGate/Workflow/LandPins.lean:65-70,107`, which `mitos-gate workflow pins` checks
  (`ci.yml:248-254`, `:296`, and `gate/workflow-pins-test.sh`), so P3-001 edits that file too, and
  it is a `gate/` change. The cached path list is pinned in `cache-key.test.sh` and in that file,
  and P3-001 keeps its 6 paths. So `run/.lake` is not cached, and `run/` points its packages at
  `core/.lake/packages`, as the other workspaces do. After P3-001, no agent-merged row adds a
  tracked toolchain or manifest, and a plugin PR touches no `.github/` file.
- **Gate 7 runs inside `accept`, offline, on a corpus that ships with its model.** A check that
  runs only at night, in code agents merge, is not a gate. `examples/acme/Models/<M>/Corpus/`
  *(new)* holds the real tool's output, as `eval/diff/` does today, and `models.lock` pins every
  file there, so a change to what gate 7 expects needs `spec-approved`. Today the lock pins only
  `.lean` files (`gate/MitosGate/Accept.lean:190-192`), and gate 0 refuses a line that names
  another file (`:320-322`). P3-002 widens both. The record binds the corpus through
  `models_lock_sha256` and gains no field. Each model also declares `reads : String → Bool`, which
  the owner reviews with `Holds`. Today the rules are `Score.GoMod.reads`
  (`eval/score/Score/GoMod.lean:10`) and `readsToy` (`eval/score/Score.lean:43`), outside the lock.
- **Gate 7 judges keys, so it tests the model.** After gates 0 to 6, `SoundWrt` and `CompleteWrt`
  (`core/Mitos/Core/Obligations.lean`) make a plugin's set of (fact kind, identity) pairs equal its
  model's on every input. So a key mismatch with the real tool is a model gap, and it ends as a
  model fix or a triage line, both under `spec-approved`. Counts are printed, not judged, because
  `CompleteWrt` checks kind and identity only. Gate 7 also catches a lookup-table model
  (`docs/process.md`, "What gate 6 does not show"), compiled code that differs from the proved
  term, and a plugin past its budget. A model written to fit the public corpus passes, and the
  owner's review of `Holds` carries that case.
- **Gate 8 needs no new code.** It is the owner's `spec-approved` on the model and its corpus
  (`.github/scripts/ci-trust.sh:15`), plus the independent verdict on the plugin PR that the merge
  rule already needs. No reviewer's reading of plugin code decides acceptance, so the roadmap's
  comment stripping before an LLM review is not built.
- **One way to run a plugin, and it never names a key.** After gates 0 to 6 pass, the gate builds a
  worker program in the judging directory and runs it under the `worker` policy of
  `gate/MitosGate/Sandbox.lean` *(new)*. `mitos-run` calls the same worker through
  `mitos-gate extract` *(new)*, which runs a plugin only when its record, recomputed from gate 0's
  inputs, equals `accepted/<P>.json` byte for byte. The worker prints marks (fact kind, identity
  kind, byte span, scope) with no key. The trusted side reads each key from bytes it holds:
  `Run.admit` *(new)* with core's `Span.text` in the runner, and gate 7 from gate 0's copy of the
  case. A mark whose span does not read is refused, so every fact in the graph is anchored even
  when a worker binary is wrong. `run/` does not require `examples/acme`, and P3-001's CI step
  checks it, so the runner cannot link a plugin.
- **Admission and evidence are spec.** `core/Mitos/Core/Spec/Run.lean` defines how marks become
  `Located` facts and how an edge gets its chain, with theorems proved in the spec for any resolver
  that satisfies `Spec.Sound`. It sits outside the plugin surface, so it may use Mathlib, moves no
  record and leaves the Challenge unchanged.
- **Three declarative pilots.** When `Holds` is membership in a function the model computes, as in
  `Models.GoMod` (`Models/GoMod.lean:72`), the plugin can be `run := facts`, and the pilot measures
  nothing. So pilot models state `Holds` as a relation over Go tokens or lines. `GoImport`: an
  import path, over a Go lexer in the model, with the identity kind `go-module`, so importing a
  module's root package gives an edge to that module. `GhaUses`: a `uses:` value in a workflow,
  over lines. `GoEnv`: `os.Getenv` and `os.LookupEnv` with a literal, over the same lexer. No
  model provides what GhaUses and GoEnv require, so they test the gate and the authors.
- **Authors build inside a sandbox.** An author did not write its model. It starts after its model,
  #282's PR and P3-007 merged, so the runner has printed the 20 known edges before a new plugin's
  facts reach it. It builds only with `gate/author-sandbox.sh`: `accept --keep` under the `author`
  policy, with no network, none of the caller's environment, writes only to its record folder and
  a scratch directory, and per-process time and memory limits. That confines the Lean code, not
  the agent. A network namespace does not scope AF_VSOCK, so the policies do not stop vsock until
  a seccomp filter (`bwrap --seccomp`) refuses every socket family but AF_UNIX, AF_INET, AF_INET6
  and AF_NETLINK. The filter is its own follow-up row in the Gate architecture milestone (the
  root's default; the other way is hosts that run authors with no vsock transport).
- **The run is pinned, batch and measured.** `run/repos.tsv` *(new)* pins a URL, a commit and a
  licence per repository. The runner reads blob bytes with `git cat-file`. No store and no
  incremental run. The resolver's work grows roughly with the square of the fact count (read in
  `core/Mitos/Impl/Resolve.lean`, not measured), so P3-007 measures it.

**Questions for the owner, with the default the plan runs on until he answers.**

1. Which three pilot conventions? Default: GoImport, GhaUses and GoEnv.
2. May plugins import Mathlib? Yes, ruled on 7 Dec (ruling A). P3-M1 and P3-M2 are not
   conditional.
3. May models import Mathlib? Yes, ruled on 7 Dec, in the same words (ruling A). The door opens
   last, when `models.lock` can carry `library` and `meaning` lines (ML-C8d, #707).
4. Is gate 8 his `spec-approved` on the model and corpus plus the verdict, with no new code? Yes.
5. Does `models.lock` pin the corpus and its triage, so each change needs `spec-approved`? Yes.
6. Which refactors come before P3-004? Default: #394 and #595 steps 1 and 2, which it builds on.
7. Does #595 step 7 (`String.utf8Len` from the library) wait for the pilot? Default: after P3-015.
8. Do author sessions run with no credentials? Default: no, only the Lean code is confined.
9. Are pinned repositories fetched or vendored? Default: the runner fetches; corpora are vendored.
10. Is 30 minutes or 8 GB on the CI runner the trigger for the resolver-at-scale row? Yes.
11. Is the rule DSL's design, and not only its requirement list, a Phase 3 row (D2 of #610)?
    Default: no, the list only, and the design is Phase 4.

## Library rules and import rules

The owner gave two rules on 28 Nov, in the project chat. In his words:

1. "all of agent that need to touch the lean source code. they could consider to use mathlib by
   default. reduce to writing prove by hand if we already have prove on mathlib already."
2. "if we have to touch the existing our lean source code and it can use mathlib for apply them.
   let's consider to refactoring before we adding new lean prove and related source code."

They are the owner's decisions. #369 records rule 1 with his pick "everywhere, gate included"
([comment](https://github.com/kitimark/mitos/issues/369#issuecomment-7241346229)), and rule 2
([comment](https://github.com/kitimark/mitos/issues/369#issuecomment-7241361346)). #595 records the
steps they widen ([comment](https://github.com/kitimark/mitos/issues/595#issuecomment-7241346447)).
The rule text for `docs/process.md` belongs to #369, so until it lands each brief carries both
rules, and the rulings A to E below. A change to an import rule is the owner's call.

He ruled on the import rules on 7 Dec, in the project chat and on a decision card, and this plan
assumes the rulings. They are lettered, so that rules 1 and 2 above keep their numbers. In his
words:

- **A.** On questions 2 and 3: "I'd like to adopt all of lean source code use Mathlib for base
  prove. so, both of 2 questions could be yes?" So plugins and models may import Mathlib.
- **B.** On trusting Mathlib: "i'd like to ask you to consider about
  principle-subtract-before-you-add as well. so, mathlib could help us to writing less prove that
  base on the prove mathlib that we can trust. so, it means we can trust the mathlib prove, if it
  incorrect so the prove will break from lean process. we might no need to duplicate our work for
  verify mathlib prove is correct or not." So a proof that Mathlib has is not proved again.
- **C.** On a decision card, "Should the gate program itself link Mathlib, or stay
  package-free?", he chose "Link Mathlib into mitos-gate". That answers owner call 3 of #658
  (ML-C6) as link.
- **D.** At 13:25 UTC on 7 Dec: "I'd like to make this mitos project trust the mathlib prove more
  than we writing the all handwritten prove." The plan reads this, not the owner's words, as: where
  Mathlib or Batteries has the lemma, a row uses it and writes no proof of its own. A hand proof is
  written only where no library has the fact, or when the file's layer may not import the library
  that does, and its reason goes in the task file's `library:` line (`docs/process.md`,
  Libraries).
- **E.** Later on 7 Dec, widening D: "And i'd like to consider to use lib that they already prove
  for re-using them for prove in this project likes mathlib, batteries, cslib, l4yaml and another
  related prove." The plan reads this, not the owner's words, as: ruling D covers every proved Lean
  library, not only Mathlib. Where a pinned library (`Init`, `Std`, Mathlib, Batteries, or the
  vendored L4YAML in the seam) has the lemma, a row uses it and writes no proof of its own. A hand
  proof is written only where no pinned library has the fact, or when the file's layer may not
  import the library that does, with its reason on the task file's `library:` line. Adding a library to a pin, CSLib included, is a trust change that the owner
  merges with `spec-approved` (#651, `docs/process.md`, Libraries). The gate hand proofs that a
  pinned library already states are listed in #912 (ML-C10), which continues #660 (ML-C9), and that
  list is the refactor-first work for the gate.

| Where Lean is written | May import today | The owner's rules | Phase 3 |
|---|---|---|---|
| `core/Mitos/Core/` outside the plugin surface, such as `Graph.lean` and `Spec/` | Init, Std, Mitos.Core, Batteries, Mathlib (`Imports.Layer.spec.allowed`) | Mathlib by default | P3-004's definitions and theorems, with Mathlib. No rule change |
| `core/Mitos/Proofs/` | adds Mitos.Impl and Mitos.Proofs to the resolver spec roots (`Imports.Layer.proofs.allowed`) | the same | `graph_evidenced_impl`. No rule change |
| The plugin surface: `core/Mitos/Core.lean` and what it imports | Init, Std, Mitos.Core (`Imports.Layer.surface.allowed`) | #369 reverses the Init and Std only ruling; #595 step 7 | No Phase 3 row edits it. Step 7 needs P3-M1 first: the judging directory has no packages (`judgeManifest`, `Accept.lean:169-171`) |
| `core/Mitos/Impl/` | Init, Std, Mitos.Core, Mitos.Impl (`Imports.Layer.impl.allowed`) | #595 step 5 | No Phase 3 row edits it |
| `core/Challenge/` | Init, Std, Mitos.Core (`Imports.Layer.challenge.allowed`) | closed in ML-C0b (#650) | No Phase 3 row edits it |
| `gate/` | Init, Std, Batteries, Mathlib, Lean, MitosGate (`Imports.Layer.gate.allowed`) | #369 includes the gate; #595 step 6 pins Mathlib for it; linked on 7 Dec (ruling C) | The gate links Mathlib through #658 (ML-C6). A gate theorem that Mathlib proves uses it there, with no hand proof. New gate code is mostly IO |
| Plugins | Init, Std, Mitos.Core, Models (`Imports.Layer.plugin.allowed`); lint parses with Init and Std (`Lint.lean:71-74`) | yes on 7 Dec (question 2, ruling A) | Yes, through the one prelude `import Mitos.Library` designed in #661. The door opens at ML-C8c (#706) |
| Models | Init, Std, Mitos.Core, Models (`examplesLayout`, `Accept.lean:158`) | yes on 7 Dec (question 3, ruling A) | Yes, through the same prelude. The door opens last, at ML-C8d (#707), when `models.lock` gains `library` and `meaning` lines. So a library bump that changes a model's meaning changes the lock |
| `run/`, `eval/` | no rule: `mitos-gate imports` checks `core/` and `gate/` only (`gate/Main.lean:213-219`) | Mathlib by default | `run/` gets Mathlib through core's require |

**Where the two rules change rows and order.**

1. Rule 2: #394 and #595 steps 1 and 2 come before P3-004 (item 3 above), which proves from their
   `Set.InjOn` forms, so nothing is proved twice.
2. Rule 1: P3-004's executable definitions sit in the spec, where Mathlib applies today, since
   `Impl/` may not import it before #595 step 5. Its proofs use lemmas read in Mathlib's source at
   v4.36.0 (rev fc4f59e, as `core/lake-manifest.json` pins): `List.nodup_zipIdx_map_snd`
   (`Mathlib/Data/List/Sigma.lean:143`) for ids that are positions, `Set.InjOn`
   (`Mathlib/Data/Set/Operations.lean:308`), and `List.inj_on_of_nodup_map` and
   `List.Nodup.map_on` (`Mathlib/Data/List/Nodup.lean:199`, `:195`).
3. Rule 2 outside Lean proofs: P3-002 moves `Score.GoMod.reads` and `readsToy` into the models
   before any new `reads` exists. P3-007 moves `Score.ingest` (`eval/score/Score.lean:73`, an
   unproved check that throws) onto `Run.admit` before `run/` adds code. P3-016 deletes the
   hand-written key compare in `eval/diff/` once gate 7 compares keys.
4. Rule 1 and rulings B to E in the gate and in plugins: the gate links Mathlib through #658
   (ML-C6), and a gate theorem that a pinned library proves uses it there and gets no hand proof.
   The refactors of existing gate hand proofs are #912 (ML-C10), not a Phase 3 row. P3-M1
   waits for what the Needs first list of #704 names: #658 merged, which needs #651 done or
   declined (its guard merged in #769 on 30 Nov, and it waits only for evidence from a real
   pin-only PR); the bump to v4.36.0, #703, #650 and #656 are merged already; #659 (ML-C7) is open,
   and ML-C8a ships its prelude with three lines without it. P3-M2 waits for P3-M1. Both merge
   before P3-013. ML-C8d, which opens the door for models, comes after P3-M2 and blocks no row.
   If #704's list and this note differ, #704's list governs.
5. #595 step 7 lands after P3-015 (question 7). If the owner wants it first, the order is #651,
   #658, P3-M1, step 7, then the model rows.
6. Every task file has a `library:` line, and its verifier checks it.

## Tasks

| # | Task | Kind | Issue |
|---|---|---|---|
| P3-001 | CI first, one early `.github` PR. `accept-plugins.sh` takes each plugin and model from `examples/acme/accepted/*.json`: its `PLUGINS` array goes, and the check that `Plugins/` and the records match stays. A record `accepted/<P>.json` names the model `Models.<P>.model` (the naming rule). One accept job per record, outside `checks`. The `run/` project *(new)*: `lakefile.toml` (requires core, not `examples/acme`), `lean-toolchain`, `lake-manifest.json`, a stub `Main.lean` and `test.sh`, in the 8 cache blocks, in the cache text that `gate/MitosGate/Workflow/LandPins.lean` pins (the two `run/` files join the hash list; the 6 cached paths stay, so `run/.lake` is not cached) and in `bump-lean.sh`. CI builds `run/`, runs `run/test.sh`, and fails when `run/` requires `examples/acme` (owner-gated: `.github/`, `gate/`) | ci | [#662](https://github.com/kitimark/mitos/issues/662) |
| P3-002 | What a model is judged on. `Models.GoMod.reads` and `Models.ToyRequire.reads` *(new)*, with the `decide` theorems from `eval/score/Score/GoMod.lean`; the scorer calls them. Gate 0 and `lock-models` pin every file under `Models/`; lint and the layout check still read only `.lean` files. Corpora for ToyRequire (by hand) and GoMod (the 13 `eval/diff` cases, their `go mod edit -json` keys, and no triage line since #694). Cheat case `corpus_case_tamper` *(new)*, rejected at gate 0. Records re-recorded (owner-gated: `gate/`, `eval/cheats/`, `docs/process.md`, `models.lock`, `spec-approved`) | model, gate | [#663](https://github.com/kitimark/mitos/issues/663) |
| P3-003 | The sandbox. `gate/MitosGate/Sandbox.lean` *(new)* states the `author` and `worker` policies as data and prints each as a command (`mitos-gate sandbox argv` *(new)*), on one `unshare` around the sandbox (the flags of `namespaced`, `gate/MitosGate/CheatsRun.lean:93`), the pinned `bwrap` and `prlimit`; `namespaced` stays unchanged. `gate/author-sandbox.sh` and the probes of `gate/sandbox-test.sh`. No plugin runs (owner-gated: `gate/`) | gate | [#664](https://github.com/kitimark/mitos/issues/664) |
| P3-004 | Admission and evidence. `core/Mitos/Core/Spec/Run.lean` *(new)*: `Mark`, `Reading`, `admit`, `graph`, `Admitted` and `EveryEdgeEvidenced` *(new)*, with `admit_admitted`, `admit_wellFormed`, `admit_accounts`, `graph_evidenced` and `graph_keeps_edges` *(new)* proved in the spec. A mark's key is read with `Span.text`; ids are positions. `graph_evidenced_impl` in `core/Mitos/Proofs/Run.lean` *(new)*; `statements.lock` (owner-gated: `core/Mitos/Core/`, `statements.lock`, `spec-approved`) | spec | none yet |
| P3-005 | The worker. `gate/MitosGate/Worker.lean` *(new)* writes the worker program into the judging directory (names from `_root_`, as the Challenge text does), builds it and runs it under `worker`. `mitos-gate extract select` and `extract run`, with the record check. `gate/extract-test.sh` *(new)*: on the 13 go.mod cases the gate's reading of the marks gives the GoMod model's facts, a one-byte plugin edit exits 2, and a plugin over its time limit is stopped. Build and per-file time, 3 runs (owner-gated: `gate/`) | gate | none yet |
| P3-006 | Gate 7. `gate/MitosGate/Corpus.lean` *(new)*, `GateId.corpus` *(new)*, its call in `accept`, the gate-number parse in `gate/MitosGate/Cheats.lean` (`:764` takes 0 to 6), and the gates text in `docs/process.md`. Cheat cases `corpus_model_gap`, `corpus_missing`, `corpus_stale_triage`, `corpus_slow` and `runtime_diverges` *(new)*. No record moves (owner-gated: `gate/`, `eval/cheats/`, `docs/process.md`) | gate | none yet |
| P3-007 | The runner, in `run/`. First `Score.ingest` moves onto `Run.admit`. `mitos-run graph` reads `run/repos.tsv` (each module's `go.mod` at its commit equals the GoMod corpus's copy under `examples/acme/Models/GoMod/Corpus/cases/`, which P3-002 makes byte-equal to `eval/diff/cases/*/module.mod`; the runner never reads `eval/diff/cases/`, so P3-016 can delete it), reads blobs, calls `extract` for each record, then `Run.graph Impl.resolve`, and writes `graph.md` and `graph.json`. `run/check-evidence.sh` re-reads each span with git and no Lean. `run/test.sh` builds a fixture git repository. Gives exit criterion 3 with fact counts, wall time and peak memory, 3 runs | tooling | none yet |
| P3-008 | Oracles: `eval/oracle/` *(new)*, a Go module with `goimport` (`go/parser`) and `goenv` (`go/ast`), and `ghauses.py` (PyYAML, as `.github/scripts/gate-tests.test.py` uses). `refresh.sh` writes a corpus's `expected.tsv` | tooling | [#669](https://github.com/kitimark/mitos/issues/669) |
| P3-009 | #328 through gate 7. #694 fixed #328 before gate 7. Its first head reverts #694's change to the GoMod model and its golden files, and gate 7 rejects case `rsc-quote`. Its last head returns to `main`'s model, and gate 7 accepts. Records re-recorded at each head. Its issue is new, because #694 closes #328 (owner-gated: `models.lock`, `spec-approved`) | model | none yet |
| P3-010 | Go lexer and the GoImport model: `Models/GoLex.lean` *(new)*, Go tokens with byte spans (comments, strings, runes, identifiers); `Models/GoImport.lean` *(new)*, a declarative `Holds` over tokens, `reads`, golden files, the adequacy module, and a corpus of sampled `.go` files plus hard cases (escapes, aliases, `import "C"`, build tags) (owner-gated: `models.lock`, `spec-approved`) | model | none yet |
| P3-011 | The GhaUses model: `Models/GhaUses.lean` *(new)* over `Mitos.lines`, `reads` for `.github/workflows/*.yml` and `*.yaml`, golden files, the adequacy module and the corpus (owner-gated: `models.lock`, `spec-approved`) | model | none yet |
| P3-012 | The GoEnv model: `Models/GoEnv.lean` *(new)* over `Models.GoLex`, `reads`, golden files, the adequacy module and the corpus (owner-gated: `models.lock`, `spec-approved`) | model | none yet |
| P3-013 | Pilot author: `Plugins/GoImport.lean` and `accepted/GoImport.json`, under the author brief | impl | none yet |
| P3-014 | Pilot author: `Plugins/GhaUses.lean` and its record, under the author brief | impl | none yet |
| P3-015 | Pilot author: `Plugins/GoEnv.lean` and its record, under the author brief | impl | none yet |
| P3-016 | One late `.github` PR. The differential run moves onto gate 7: `eval/diff/` keeps its Go adapter, `--refresh` and `check-pins.sh`, which now use the GoMod corpus, and its compare, triage reader and `cases/` go. `check-pins.sh` reads the corpus's licences (`licences/<case>/`). `pins.tsv` and `licences.tsv` stay, because `check-pins.sh` and exit criterion 3 read them. Nightly: refresh each corpus with its oracle and fail on any change, run the graph on the pinned repositories, run `check-evidence.sh` (owner-gated: `.github/`) | ci | none yet |
| P3-017 | `reports/phase-3-pilot.md`: the numbers of exit criterion 8 and the requirement list for the rule DSL | doc | none yet |
| P3-M1 | ML-C8a (#704) and ML-C8b (#705) of the ML-C8 design (#661): the library environment with the door closed, then gate 3's check of compiled code. #704's Needs first applies: #658 and, through it, #651 done or declined. The old `mathlib_rev` record field is dropped, and #704's body does not replace it: its pin (`gate/library-pin.txt`) is checked at gate 0 against `core/lake-manifest.json`, but the accepted record hashes the toolchain and `core/` files, not the manifest or the pin, so a library bump on the same toolchain changes no record. Their issues must also carry these gaps: the record carries the pin's `manifest` line, gate 0 cases `judge_package_swap` and a stale-pin case, and an author sandbox that sees the built packages read-only (all in ML-C8a) (owner-gated: `gate/`, `eval/cheats/`, `.github/`) | gate | none: ML-C8 (#661) covers it |
| P3-M2 | ML-C8c (#706): gate 1's library mode, and the door opens for plugins. Models follow in ML-C8d (#707), whose issue must carry the case `model_imports_mathlib` (owner-gated: `gate/`, `eval/cheats/`) | gate | none: ML-C8 (#661) covers it |

Each open row gets an issue in the Phase 3 milestone once this plan merges, and its status lives in
that issue and its PRs. Before a row starts, the Architect writes its task file. P3-007 gets a
contract at plan time, completed after P3-005 merges. The design pass fills the `library:` line of
the Design block of `tasks/TEMPLATE.md`: the library definitions and lemmas the row uses, read at
the pinned tag, or why none applies.

**The corpus format.** This plan fixes it, so P3-002, P3-006 and the model rows build in parallel.

```text
Models/<M>/Corpus/pins.tsv      case  path  repository  revision  licence (SPDX)
Models/<M>/Corpus/expected.tsv  case  fact kind  identity kind  key
Models/<M>/Corpus/triage.tsv    case  missing|extra  fact kind  identity kind  key  issue
Models/<M>/Corpus/cases/<case>  the file's exact bytes (.gitattributes: * -text)
Models/<M>/Corpus/licences/<case>/  LICENSE, and NOTICE where the repository has one
```

Gate 7 passes when, for every case: `reads` holds on its path; the worker ends within the budget;
every mark's span reads in the case's bytes; the set of (fact kind, identity kind, key) equals
`expected.tsv` after the triage lines; and every triage line is used.

## Running Phase 3 in parallel

Each row is one agent, one worktree and one PR. At most about three builders run at once, the core
lane included, and one PR that touches `core/` is open at a time (`docs/process.md`,
Parallelism). In the graph, thick arrows are the critical path, solid arrows wait for a merge, and
colours are the classes under "Who decides".

```mermaid
flowchart TD
  own["W0: plan merge, owner questions"] --> p1[P3-001] & p3[P3-003] & p8[P3-008]
  own ==> p2[P3-002]
  k394["#394, PR #638 (core, merged)"] --> ks1["#595 step 1 (core)"]
  k282["#282's spec PR, #641 (core, merged)"] --> ks1
  ks1 --> ks2["#595 step 2 (core)"] --> p4[P3-004] --> p7[P3-007]
  rev["W0: Phase 2 review"] --> p1 & p2 & p3 & p4
  p2 ==> p5[P3-005]
  p3 --> p5
  p1 & p5 --> p7
  p5 ==> p6[P3-006]
  p6 --> p9[P3-009]
  p2 & p8 --> p10[P3-010] --> p12[P3-012]
  p2 & p8 --> p11[P3-011]
  p10 & p11 & p12 --> a["P3-013, P3-014, P3-015 authors"]
  p6 --> a
  p7 --> a
  a ==> p17[P3-017]
  p6 & p7 & p8 --> p16[P3-016]
  k651["#651, ML-C0c (evidence or decline)"] --> ml6["#658, ML-C6 (gate)"]
  p6 ==> m1[P3-M1]
  ml6 & p4 --> m1
  m1 ==> m2[P3-M2] ==> a
  m2 --> m3["ML-C8d (#707)"]
  classDef A fill:#d1fae5,stroke:#047857,color:#111
  classDef B fill:#fee2e2,stroke:#b91c1c,color:#111
  classDef C fill:#fef3c7,stroke:#b45309,color:#111
  class ks1,p7,p8,a,p17 A
  class k282,k394,ks2,p1,p2,p3,p4,p5,p6,p9,p10,p11,p12,p16,m1,m2,m3,ml6,k651 B
  class own,rev C
```

**Waves.** A row starts when every row it waits for has merged, the owner's merges included.

| Wave | Runs at once | Waits for |
|---|---|---|
| W0 | The owner's calls: this plan's merge, the questions above, the Phase 2 review and #651 (evidence from a real pin-only PR, or decline). The core lane: #394 (core, PR #638) and #282's spec PR (core, PR #641), both merged on 28 and 29 Nov | nothing |
| W1 | #595 step 1 (core). P3-002. P3-008 | #394 and #282's PR; the Phase 2 review and this plan's merge; this plan's merge |
| W2 | #595 step 2 (core). P3-001. P3-003 | step 1; this plan's merge and the Phase 2 review; this plan's merge and the Phase 2 review |
| W3 | P3-004 (core). P3-005. P3-010 | step 2 and the Phase 2 review; P3-002 and P3-003; P3-002 and P3-008 |
| W4 | P3-006. P3-007. #658 (ML-C6) | P3-005; P3-001, P3-004 and P3-005; #651 done or declined |
| W5 | P3-011. P3-012. P3-M1 (ML-C8a, then ML-C8b) | P3-002 and P3-008; P3-010; P3-004, P3-006 and #658 |
| W6 | P3-009. P3-016. P3-M2 (ML-C8c) | P3-006; P3-006, P3-007 and P3-008; P3-M1 |
| W7 | P3-013. P3-014. P3-015 | each its model, P3-006, P3-007 and P3-M2 |
| W8 | P3-017. ML-C8d (#707) | the three authors; P3-M2 |

Without the library rows, P3-009 would run in W5, the authors in W6, and P3-016 and P3-017 in W7.
P3-M1 takes P3-009's slot in W5, P3-M2 runs in W6 with P3-009 and P3-016, the authors move to W7
and P3-017 to W8. ML-C8d blocks no row, so it may run in any free slot after P3-M2. #658 takes W4's
free slot. If #651's evidence is late, #658 and so P3-M1 wait, and the owner may decline #651.

The longest chain of dependencies, read over the Waits-for column, is W0's owner calls (this plan's
merge or the Phase 2 review), P3-002, P3-005, P3-006, P3-M1 as ML-C8a then ML-C8b, P3-M2 as ML-C8c,
the authors and P3-017: eight rows on waves W1, W3 to W8, after W0. Seven of its merges are the
owner's, all trust-critical gate PRs: P3-002, P3-005, P3-006, ML-C8a's two parts, ML-C8b and ML-C8c.
P3-005 also waits for P3-003 in W2, and ML-C8a also for #658 in W4. The core chain, #394 and #282's
PR (merged), #595 steps 1 and 2, P3-004 and P3-007, has two waves of slack: P3-007 ends in W4, and
the authors start in W7. Its P3-004 also feeds ML-C8a, and by a bare count of rows it ties with
P3-002, P3-005 and P3-006 at three rows before ML-C8a. In the table it has one wave of slack, P3-004
in W3 against P3-006 in W4. The chain P3-002, P3-010 and P3-012 ends in W5, so it has one wave. W4
had one free slot, since #282's PR left it, and #658 takes it. So no model row moves into W4, and
the authors still wait for P3-M2.

**Paths.** A row writes only its Owns cell, its task file `tasks/<row>-<slug>.md` and its own
run-log file. It writes a path the owner keeps (`CLAUDE.md`, "What stays with the user") only where
its cell names it, and then the owner merges. "Shared files" orders a path that two cells name.

| Row | Owns | Reads | Also must not touch |
|---|---|---|---|
| P3-001 | `.github/scripts/accept-plugins.sh` and its test, the accept job, the `run/` steps and the 5 Lean cache blocks of `.github/workflows/ci.yml`, the cache blocks of `.github/workflows/land.yml` and `.github/actions/setup/action.yml`, `.github/scripts/bump-lean.sh` and its test, `.github/scripts/cache-key.test.sh`, `.github/scripts/cheat-shard.test.sh`, `.github/scripts/gate-tests.test.py`, `.github/scripts/run-boundary.sh` *(new)* and its test, `gate/MitosGate/Workflow/LandPins.lean` (the hash list of its cache text), `gate/lake-no-cache-check.py`, `run/lakefile.toml`, `run/lean-toolchain`, `run/lake-manifest.json`, `run/Main.lean`, `run/test.sh` | `examples/acme/accepted/*.json`, `gate/workflow-pins-test.sh`, `eval/diff/lakefile.toml` | `.github/workflows/nightly.yml`, the rest of `gate/`, `eval/`, `examples/` |
| P3-002 | the `reads` definitions in `examples/acme/Models/GoMod.lean` and `ToyRequire.lean`, `examples/acme/Models/GoMod/Corpus/` and `ToyRequire/Corpus/` *(new)*, `examples/acme/models.lock`, `examples/acme/accepted/*.json`, `modelFiles` and the gate 0 lock check in `gate/MitosGate/Accept.lean`, one new case in `eval/cheats/`, `eval/score/Score/GoMod.lean`, the `reads` calls in `eval/score/Score.lean`, `gate/LintTest.lean`, `copyLeanTree` in `gate/MitosGate/Util.lean`, the `lock-models` text in `gate/Main.lean`, in `docs/process.md` the `models.lock` row of the lock table, the gate 0 cell of the gates table and two sentences of the cheat corpus section | `eval/diff/cases/`, `eval/diff/triage.tsv`, `eval/diff/licences.tsv`, `eval/diff/pins.tsv`, the network (the pin recipe) | each model's `Holds`, `examples/acme/Plugins/`, `eval/diff/` |
| P3-003 | `gate/MitosGate/Sandbox.lean`, the `sandbox` case of `gate/Main.lean`, `gate/author-sandbox.sh`, `gate/sandbox-test.sh` | the judging directory in `gate/MitosGate/Accept.lean` | `gate/MitosGate/Accept.lean`, `gate/MitosGate/Watch/`, the other cases of `gate/Main.lean` |
| P3-004 | `core/Mitos/Core/Spec/Run.lean`, one import line in `core/Mitos/Core/Spec.lean`, `core/Mitos/Proofs/Run.lean`, `statements.lock` | `core/Mitos/Core/Graph.lean`, `core/Mitos/Core/Spec/Derivations.lean`, `core/Mitos/Proofs/Resolve/` | `core/Mitos/Core.lean` and what it imports, `core/Challenge/`, `core/comparator.json`, `core/Mitos/Impl/`, `examples/` |
| P3-005 | `gate/MitosGate/Worker.lean`, the judging-directory writer in `gate/MitosGate/Accept.lean` (factored, no change in behaviour), the `extract` case of `gate/Main.lean`, `gate/extract-test.sh` | `gate/MitosGate/Sandbox.lean`, `examples/acme/` | `gate/MitosGate/GateId.lean`, `gate/MitosGate/Watch/`, the other cases of `gate/Main.lean` |
| P3-006 | `gate/MitosGate/Corpus.lean`, `gate/MitosGate/GateId.lean`, the gate 7 call in `gate/MitosGate/Accept.lean`, the gate-number parse in `gate/MitosGate/Cheats.lean`, new cases in `eval/cheats/` and each strengthened `expect` line it lists, the gates table but its gate 0 cell (P3-002's), the gate 7 and 8 text and the sentence on them at `docs/process.md:380` | `gate/MitosGate/Worker.lean`, `examples/acme/Models/*/Corpus/` | `examples/acme/Models/`, `examples/acme/models.lock`, `eval/diff/` |
| P3-007 | all of `run/` but `run/lean-toolchain`, `ingest` in `eval/score/Score.lean`. A new require in `run/`, or a key or value of `run/lakefile.toml` outside the schema of `.github/scripts/run-boundary.sh`, needs a `.github/` change, which the owner merges | `core/Mitos/Core/Spec/Run.lean`, the worker protocol, `eval/diff/pins.tsv` and `licences.tsv`, `examples/acme/Models/GoMod/Corpus/` | `examples/acme/`, `gate/`, `core/`, `.github/` |
| P3-008 | `eval/oracle/` *(new)* | `eval/diff/Diff/Go.lean`, `.github/scripts/install-go.sh` | `eval/diff/`, `examples/acme/` |
| P3-009 | `examples/acme/Models/GoMod.lean`, `examples/acme/Models/GoMod/`, `examples/acme/models.lock`, `examples/acme/accepted/*.json`, `examples/acme/Plugins/GoMod.lean` only if its proof breaks | #328, #694, `eval/diff/cases/rsc-quote/` | `examples/acme/Models/ToyRequire*`, `eval/diff/` |
| P3-010 to P3-012 | `examples/acme/Models/<M>.lean` and `examples/acme/Models/<M>/` *(new)*, with `Models/GoLex.lean` in P3-010; `examples/acme/models.lock`, `examples/acme/accepted/*.json` | `eval/oracle/`, `core/Mitos/Core/Lines.lean`, `examples/acme/Models/GoMod/`; `Models/GoLex.lean` in P3-012 | `examples/acme/Plugins/`, the other models (a lexer change is its own model PR) |
| P3-013 to P3-015 | `examples/acme/Plugins/<P>.lean`, `examples/acme/accepted/<P>.json` | `examples/acme/Models/<M>*`, `core/Mitos/Core/` | `examples/acme/Models/`, `examples/acme/models.lock`, `eval/cheats/`, the other plugins |
| P3-016 | `.github/workflows/nightly.yml`, the differential step of `.github/workflows/ci.yml`, `eval/diff/` | every row | `examples/acme/` |
| P3-017 | `reports/phase-3-pilot.md` | `ops/runs/`, the run outputs | everything else |
| P3-M1, P3-M2 | the `touches:` of each ML-C8 issue: #704 and #705 for P3-M1, #706 for P3-M2, and #707 for ML-C8d | `core/lake-manifest.json` | the `must_not_touch:` of each issue |

**Shared files.** These rules keep parallel rows apart with no change outside `plan/`.

1. **Generated files** (`statements.lock`, `examples/acme/models.lock`, `accepted/*.json`). No merge
   or rebase regenerates them. A row that moves their inputs regenerates them at its head after its
   last rebase, never by hand. A record hashes the plugin, `models.lock`, the plugin-surface
   closure of `core/` (`gate/MitosGate/Accept.lean:299-301`), the two generated Challenges and the
   toolchain (`writeRecord`, `:700-712`). So P3-004 and P3-006 move no record, and P3-002, P3-009,
   every model row, #282's PR and a toolchain bump move every record.
2. **The models lane.** P3-002 and P3-009 to P3-012 change `models.lock`, as does every model fix.
   They merge one at a time, and the later one rebases and regenerates.
3. **The core lane.** P3-004 shares `core/` and `statements.lock` with #282's PR (#641) and the
   Mathlib track (#394 as PR #638, #595). One core PR merges at a time. #638 and #641 are open and
   wait for the owner, and the second to merge rebases and regenerates `statements.lock`. #595
   steps 1 and 2 follow them, P3-004 follows step 2, and steps 3 onward come after P3-004.
   ML-C8a (P3-M1) adds `core/Mitos/Library.lean`, the prelude, so it is a core PR too: it comes
   after P3-004 in this lane, and #704 proposes that the file needs `spec-approved`.
4. **The gate lane.** P3-002, P3-005, P3-006, P3-M1, P3-M2 and ML-C8d edit
   `gate/MitosGate/Accept.lean` in that order. P3-001 edits
   `gate/MitosGate/Workflow/LandPins.lean`, which no other row owns. P3-003 and P3-005 add cases
   to `gate/Main.lean`, beside the `watch` arm that P2-013 added, and ML-C8a (the `libraries`
   verbs), ML-C8b and ML-C8d edit `gate/Main.lean` after them. The
   open Watch rows that edit `gate/` (P2-016 to P2-022) write `gate/MitosGate/Watch/`
   and `WatchCli.lean` and no `Main.lean` case, and #595 step 6 also
   edits `gate/`. A row that resolves a conflict there lists the
   file, and its verifier reads the resolution against both sides.
5. **`eval/score/Score.lean` and `docs/process.md`.** P3-002 edits the `reads` calls, the lock
   table, the gate 0 cell of the gates table and two sentences of the cheat corpus section.
   P3-007 moves `ingest`, and P3-006 edits the rest of the gates text, rebased onto P3-002.
   #369's rule text is elsewhere.
6. **`eval/cheats/`.** New case directories collide with nothing. An existing `expect` line changes
   only as a strengthening, such as `comparator_only=accept` to `reject@7`, which the PR lists.
7. **Two copies of the go.mod cases and their triage** live from P3-002 to P3-016: the GoMod corpus
   and `eval/diff/`. #694 removes the #328 lines before P3-002 makes the first copy, and P3-016
   deletes the second copy.
8. **`.github/`, `ops/runs/`, `tasks/`.** Only P3-001, P3-016 and ML-C8d write `.github/`.
   ML-C8a's check runs in CI through `gate/libraries-test.sh`. So a new dependency of the runner,
   or a `run/lakefile.toml` key outside P3-001's schema, is the owner's merge. Run-log and task
   files carry the row id (`ops/runs/<UTC date>/<row>-builder-<attempt>.json`).

**Who decides.**

- **A, an agent carries and merges it:** P3-007, P3-008, P3-013 to P3-015, P3-017, and #595 step 1.
- **B, the owner merges it, and its agent stops at verified and green:** P3-002 (`gate/`,
  `eval/cheats/`, `docs/process.md`, and `models.lock` with `spec-approved`); P3-004 (spec,
  `spec-approved`); P3-009 to P3-012 (`models.lock`, `spec-approved`); P3-003 and P3-005
  (`gate/`); P3-006 (`gate/`, `eval/cheats/`, `docs/process.md`); P3-M1, P3-M2 and ML-C8d (`gate/`,
  `eval/cheats/`, and `.github/` in ML-C8d); P3-001 (`.github/`, `gate/`) and P3-016
  (`.github/`). P3-M1 is three PRs: ML-C8a in two parts, then ML-C8b. ML-C8a part 1 is the
  prelude, the pin and `libraries --check`, with no `.github/` or `eval/cheats/` change. Part 2 is
  the library judging directory, gate 0's library checks and cases, the author sandbox's bind of
  the packages and the record's `manifest` field. So that is 16 owner merges, plus #595 step 2
  and #658 (#282's PR, #641, and #394, #638, merged already; #651's guard merged in #769, so it is
  no merge to come). Each needs an `opus` verifier at `xhigh` or above.
- **C, an owner decision comes first:** this plan's merge; the Phase 2 review; the questions above;
  every triage line; each model fix after a counterexample; the scale trigger, if P3-007's numbers
  pass it; an unclear licence of a corpus file or a pinned repository.

**Brief template.** The root fills one per row from that row's cells.

```text
Goal: <Phase 3's goal, one line>. Task: <row>, issue #<n>: <the row's text>.
Role: PR owner; opus, xhigh for Lean proofs, a spec or a trust path, else sonnet, high.
Start: worktree at main <sha>, after <the rows it waits for> merged.
Owns: <Owns cell>, tasks/<row>-<slug>.md, ops/runs/<UTC date>/<row>-builder-<attempt>.json.
Reads: <Reads cell>. Writes nothing else. Never adds spec-approved.
Libraries: the owner's rules 1 and 2 and rulings A to E (plan/phase-3.md). Search Init, Std,
  Mathlib and Batteries (and the vendored L4YAML, in the seam) at the pinned tag before a hand
  proof. Where a library has the lemma, use it and write no proof of your own (rulings D and E); a
  hand proof is for where no pinned library has the fact, or the file's layer may not import the
  library that does, and needs its reason in the task file's library: line. Fill that line, and refactor Lean
  you touch to the libraries first (#912 lists the gate sites). Never add an import that its
  file's rule forbids, and never add a library to a pin (a trust change, docs/process.md,
  Libraries).
Gate before each push, the lines the change can affect (docs/process.md, "What runs where"):
  lake build && lake exe mitos-gate imports && lake exe mitos-gate lock --check
  cd core && lake check && lake comparator --paranoid
  .github/scripts/accept-plugins.sh --record
  lake exe mitos-gate cheats <new or edited cases>
  lake --dir run build && run/test.sh && .github/scripts/run-boundary.sh
Done when: <observable result>; generated files regenerated at the head; PR says Closes #<n>;
  gate green at the head; every bot thread answered.
Stop and report when: an edit falls outside Owns; a statement or a model looks false
  (counterexample, model issue); a theorem, gate, cheat case or expect line would weaken.
Budget: <iterations> iterations, <hours> h wall; when it runs out, a stuck report.
Report: PR, head, each check and result, resolved conflicts, post ids. No session link or ID.
Author rows also: you did not write <M>; do not read eval/cheats/ or other plugins. Run as a
  normal user; P3-013's design says how the author session gets one. Each iteration is one
  gate/author-sandbox.sh accept --workspace examples/acme --plugin <P> --model <M> --keep;
  --paranoid at the end, --record last. A key mismatch at gate 7 is a model gap: open
  a model issue with the case, the key and a golden file, and stop (counterexample). Budget 40
  accept runs and 6 h (no prior number). Report failures by gate, library sites and tokens.
```

## Deferred

- **The resolver at scale:** a sorted or hashed resolver with an equivalence proof to
  `Impl.resolve`, when P3-007's run passes 30 minutes or 8 GB. Contract only at plan time.
- **Counts at gate 7,** if a later obligation pins one fact per place. **The scorer on the
  runner,** so that plugins run one way everywhere.
- **lean-lsp-mcp in the author loop,** and an `author` command that counts iterations itself.
- **Anchoring of a `binds` target,** which still crosses the wire as text. Path-aware extractors,
  and prefix resolution from Go packages to modules.
- **JSON, TOML and YAML layers,** impact in the runner's output, the SQLite store, incremental
  runs, staged judging (#55), a derivation certificate checker, and the rule DSL (Phase 4).

## Out of scope

Land (#508, #193), the Watch track (P2-014 to P2-029; P2-013, #562, is closed), and the rest of
the Gate architecture milestone: #595 and #369 are ordered here but owned there, and #461 and #55
stay there. Also #475, and the toolchain bump #147, which this plan only orders.
