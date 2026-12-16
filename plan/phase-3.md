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
at v4.36.0. The 8 Dec edit (ruling F, P3-M1, the dropped library rows) was read at `main`
871c749. The later 8 Dec edit (gate 1 reads library syntax; the `library:` field and rules 1 and 2
dropped as rules) was read at `main` 338afe1, with #919 open over REST on 8 Dec.
The 9 Dec edit (the test rule of call 1, the sandbox's new names, the stale `run/test.sh` lines) was
read at `main` 27d8222. The 14 Dec edit (#647: the *(new)* marks, the retired Land writer, the
merged core PRs, exit criteria 1 and 3, and the waves) was read at `main` f8c0b1e. Every *(new)*
mark was checked there, and only names absent at f8c0b1e keep one.

**P3-001 cache scope after the Land writer retirement.** The inventory below records the
planning revision. Exclude the retired `land.yml` cache step and `LandPins.lean` from every
P3-001 path list and dependency. The shared setup action owns the remaining cache blocks,
and `mitos-gate workflow cache-key` (`gate/MitosGate/Workflow/CacheKey.lean`) checks that only `main-cache.yml` saves the tree and that its key hashes every toolchain and manifest.
P3-001 still owns its `LAKE_NO_CACHE` check change (now `gate/MitosGate/Workflow/NoCache.lean`) and retains its gate-lane dependency.

**Approval update (#1124).** The label no longer gates CI. The Phase 3 owner model review,
independent model authorship and sandboxed author evidence remain part of the experiment.
Historical decisions below that name the label describe the policy at the time.

**Exit criteria**

1. **Gates 0 to 7.** `lake exe mitos-gate accept --all --record` accepts every record in
   `examples/acme/accepted/` through gates 0 to 7 with `--paranoid`, in the `accept` lane. In the
   `cheat-shard` lanes, `mitos-gate cheats --shard k/3` gives each new gate 7 case the verdict of
   its `expect` (`cheat_run` in `.github/scripts/ci-lane.sh`), and `prove` aggregates the shard
   logs (`mitos-gate cheats aggregate`, in the same script's `prove`).
2. **The run spec.** `cd core && lake check` and `lake exe mitos-gate lock --check` pass with
   `core/Mitos/Core/Spec/Run.lean`, and `Mitos.Proofs.graph_evidenced_impl` has
   standard axioms only. `lake comparator --paranoid` passes with the Challenge unchanged.
3. **The graph.** `lake --dir run exe mitos-run graph --repos run/repos.tsv --out <dir>` exits 0 on
   the 13 repositories of `eval/diff/pins.tsv`, each at the commit of its pinned version. Counting
   only edges whose two facts sit in the `go.mod` files of the pinned modules, the files of the
   GoMod corpus, `examples/acme/Models/GoMod/Corpus/cases/` (byte-equal through P3-002 to the
   `module.mod` copies in `eval/diff/cases/`, which P3-016 deletes; for gopls that is
   `gopls/go.mod`, not the repository's root `go.mod`), its repo-level edges are exactly these 20 (4
   from `// indirect` requires): argo-cd to cobra, go-redis, grpc and kubernetes; etcd to cobra,
   grpc and zap; gh-cli to cobra and grpc; kubernetes to cobra, grpc and zap; prometheus to grpc and
   zap; tailscale to cobra, prometheus and zap; traefik to go-redis, grpc and zap. The run reads
   whole repositories, so it also reads other `go.mod` files, such as the root `go.mod` of
   golang/tools, which six other pinned modules require (gopls, the seventh, is inside
   golang/tools). Those edges are printed and are outside this count. `run/check-evidence.sh` finds
   0 mismatches over every span. The PR gives wall time and peak memory over 3 runs. A `run/RunTest`
   suite passes in CI (`lake --dir run test`, #933 replaced `run/test.sh`): on a fixture git
   repository it prints the expected graph, and with one byte changed in an accepted plugin
   `mitos-run` exits 2 and names the plugin.
4. **The pilot.** The models `GoImport`, `GhaUses` and `GoEnv` merged after owner review.
   At least two of their plugins are on `main` and pass gates 0 to 7, and the third ends, as the
   pilot report says, `merged`, `stuck` or `counterexample`. Each author did not write its model,
   started after it merged, and built only through `lake exe mitos-gate sandbox author`, as its
   attempt's PR says.
   The suites `SandboxArgv`, `SandboxProbes` and `SandboxAuthor` of `lake test` pass in CI:
   a probe build is stopped when it opens a socket in a family that a network namespace scopes,
   writes outside its record folder and its scratch directory, reads the caller's environment,
   loops, or passes its per-process memory limit.
5. **A model bug through gate 7.** With #694's change to the GoMod model reverted and no triage
   line, gate 7 rejects GoMod on case `rsc-quote` (#328). With `main`'s model, gate 7 accepts it.
   Both CI runs are linked in P3-009's issue. Each gap a pilot finds is a model issue.
6. **Attempt numbers.** The pilot report gives every author attempt, at least 3, with its
   iterations (its `accept` runs), its wall time in minutes, its outcome (`merged`, `stuck`,
   `counterexample` or `abandoned`) and its tokens: the output plus cache-read total of
   `.claude/scripts/usage-sum.sh --tokens` over its journals. Each number links the attempt's PR
   or CI run it comes from. There is no separate run record.
7. **CI time.** `checks` and each accept job finish within their `timeout-minutes` on 5
   consecutive runs of `main` (`gh run list --workflow ci.yml --branch main --limit 5`).
8. **The pilot report.** `reports/phase-3-pilot.md` *(new)* gives, for each attempt of each
   convention, the iterations, wall time and tokens of item 6 and the gate of each failed `accept`
   run, and ends with the requirement list for the rule DSL.

## Before Phase 3 starts

Rows that touch `core/` or `gate/` start after item 1: P3-001 (it edited
`gate/`), P3-002, P3-003 and P3-004 wait for it themselves, and the
other gate rows follow them. P3-004 also waits for items 2 and 3, because one core PR merges at a
time, and the author rows start after item 2 through P3-004 and P3-007. P3-008 touches neither
`core/` nor `gate/`, so it starts when this plan merges.

1. **The Phase 2 review and close**. The nightly of 28 Nov passed
   (run at 00fae4d). Of P2-000 to P2-012 the only open row is P2-011 (#147), which sits in the CI
   and toolchain milestone. P2-014 to P2-029 (#563 to #578) are open rows of `plan/phase-2.md` too:
   the Watch track, in its own milestone with no Phase 2 exit criteria (P2-013, #562, is closed).
   The Phase 2 milestone itself has 14 open issues: 13 follow-up lists and #328, which #694
   closes.
2. **#282's spec PR, #641.** The owner answered
   [`282 yes`](https://github.com/kitimark/mitos/issues/282#issuecomment-7241870714) on 28 Nov at
   15:57 UTC. The [record](https://github.com/kitimark/mitos/issues/282#issuecomment-7241804767)
   before it says a PR owner opens a spec PR in `core/Mitos/Core/Obligations.lean`, with a cheat
   case that reorders or repeats facts. It is PR #641, opened at 17:15 UTC on 28 Nov and merged at
   23:45 UTC, and it is not a Phase 3 row. #638 (item 3) merged after it, on 29 Nov,
   as one core PR merges at a time. #595 step 1 and P3-004 waited for both. So every author
   starts after #641, and every pilot plugin proves the new obligation from its first line.
3. **Refactor first on the core lane** (an ordering note from the owner's rule 2, below, not a
   rule `docs/process.md` states). P3-004 builds on
   `WellFormed.injOn` (`core/Mitos/Core/Graph.lean:75`) and `derivations_key_inj` on `Set.InjOn`
   (`core/Mitos/Core/Spec/Derivations.lean:62`). When this plan was written they were
   `WellFormed.eq_of_id` and `derivations_key_inj` on ids. #394, PR #638, opened at 16:50 UTC on
   28 Nov and merged on 29 Nov, replaced the first with `WellFormed.injOn`, and `WellFormed`
   stays `Nodup` (`Graph.lean:73`). #595 step 2 restated the second on `Set.InjOn`, after step 1
   in #595's order. So P3-004 waits for #394, then #595 steps 1 and 2. Steps 3 and 4 are not needed.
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
  save), which must hash every tracked one (`mitos-gate workflow cache-key`, which
  `Suite.WorkflowCacheKey` runs in the `lean-tests-0` lane), and to the workspace lists of `bump-lean.sh` (`:223-227`, `:278-283`,
  `:341-344`). At planning time `land.yml`'s cache text was pinned a second time in
  `gate/MitosGate/Workflow/LandPins.lean`. Both are retired with the Land writer (the note above),
  so the cached path list is pinned only in `gate/MitosGate/Workflow/CacheKey.lean`, a `gate/`
  file, and P3-001 kept its 6 paths. So `run/.lake` is not cached, and `run/` points its packages at
  `core/.lake/packages`, as the other workspaces do. After P3-001, no agent-merged row adds a
  tracked toolchain or manifest, and a plugin PR touches no `.github/` file.
- **Gate 7 runs inside `accept`, offline, on a corpus that ships with its model.** A check that
  runs only at night, in code agents merge, is not a gate. `examples/acme/Models/<M>/Corpus/`
  holds the real tool's output, as `eval/diff/` does today, and `models.lock` pins every
  file there, so a change to what gate 7 expects needs owner review. Today the lock pins only
  `.lean` files (`gate/MitosGate/Accept.lean:190-192`), and gate 0 refuses a line that names
  another file (`:320-322`). P3-002 widens both. The record binds the corpus through
  `models_lock_sha256` and gains no field. Each model also declares `reads : String → Bool`, which
  the owner reviews with `Holds`. Today the rules are `Score.GoMod.reads`
  (`eval/score/Score/GoMod.lean:10`) and `readsToy` (`eval/score/Score.lean:43`), outside the lock.
- **Gate 7 judges keys, so it tests the model.** After gates 0 to 6, `SoundWrt` and `CompleteWrt`
  (`core/Mitos/Core/Obligations.lean`) make a plugin's set of (fact kind, identity) pairs equal its
  model's on every input. So a key mismatch with the real tool is a model gap, and it ends as a
  model fix or a triage line, both reviewed by the owner. Counts are printed, not judged, because
  `CompleteWrt` checks kind and identity only. Gate 7 also catches a lookup-table model
  (`docs/process.md`, "What gate 6 does not show"), compiled code that differs from the proved
  term, and a plugin past its budget. A model written to fit the public corpus passes, and the
  owner's review of `Holds` carries that case.
- **Gate 8 is human review.** It is the owner's review of the model and its corpus, not a label or a CI step.
  No reviewer's reading of plugin code decides acceptance, so the roadmap's comment stripping
  before an LLM review is not built.
- **One way to run a plugin, and it never names a key.** After gates 0 to 6 pass, the gate builds a
  worker program in the judging directory and runs it under the `worker` policy of
  `gate/MitosGate/Sandbox.lean`. `mitos-run` calls the same worker through
  `mitos-gate extract`, which runs a plugin only when its record, recomputed from gate 0's
  inputs, equals `accepted/<P>.json` byte for byte. The worker prints marks (fact kind, identity
  kind, byte span, scope) with no key. The trusted side reads each key from bytes it holds:
  `Run.admit` with core's `Span.text` in the runner, and gate 7 from gate 0's copy of the
  case. A mark whose span does not read is refused, so every fact in the graph is anchored even
  when a worker binary is wrong. `run/` does not require `examples/acme`, and P3-001's CI step
  checks it, so the runner cannot link a plugin.
- **Admission and evidence are spec.** `core/Mitos/Core/Spec/Run.lean` defines how marks become
  `Located` facts and how an edge gets its chain, with theorems proved in the spec for any resolver
  that satisfies `Spec.Sound`. It may use Mathlib, as every file may. It sits outside the plugin
  surface, so it moves no record and leaves the Challenge unchanged.
- **Three declarative pilots.** When `Holds` is membership in a function the model computes, as in
  `Models.GoMod` (`Models/GoMod.lean:72`), the plugin can be `run := facts`, and the pilot measures
  nothing. So pilot models state `Holds` as a relation over Go tokens or lines. `GoImport`: an
  import path, over a Go lexer in the model, with the identity kind `go-module`, so importing a
  module's root package gives an edge to that module. `GhaUses`: a `uses:` value in a workflow,
  over lines. `GoEnv`: `os.Getenv` and `os.LookupEnv` with a literal, over the same lexer. No
  model provides what GhaUses and GoEnv require, so they test the gate and the authors.
- **Authors build inside a sandbox.** An author did not write its model. It starts after its model,
  #282's PR and P3-007 merged, so the runner has printed the 20 known edges before a new plugin's
  facts reach it. It builds only with `lake exe mitos-gate sandbox author`: `accept --keep` under
  the `author` policy, with no network, none of the caller's environment, writes only to its record folder and
  a scratch directory, and per-process time and memory limits. That confines the Lean code, not
  the agent. A network namespace does not scope AF_VSOCK, so the policies do not stop vsock until
  a seccomp filter (`bwrap --seccomp`) refuses every socket family but AF_UNIX, AF_INET, AF_INET6
  and AF_NETLINK. The filter is its own follow-up row in the Gate architecture milestone (the
  root's default; the other way is hosts that run authors with no vsock transport).
- **The run is pinned, batch and measured.** `run/repos.tsv` pins a URL, a commit and a
  licence per repository. The runner reads blob bytes with `git cat-file`. No store and no
  incremental run. The resolver's work grows roughly with the square of the fact count (read in
  `core/Mitos/Impl/Resolve.lean`, not measured), so P3-007 measures it.
- **Tests: a theorem first, then the two layers of milestone 14 (#893).** What a theorem can state
  is a theorem (`CLAUDE.md`, Lean first). A test of Lean code goes in a `lake test` suite, in
  `gate-test/MitosGateTest/Suite/`, or under `run/`'s driver (#933), even when
  its fixture needs Git, Lake or `bwrap`: the suite starts those programs from Lean, and a `bwrap`
  case goes through the sandbox's launcher (`Sandbox.spawn`). A case reaches Lean code through a
  function or through `mitos-gate` or `mitos-run`. Shell or Python is only for testing non-Lean
  code: the Go and Python oracles, a JavaScript action, a shell script under test. An outside
  checker stays non-Lean on purpose, because it checks Lean's results from outside and one bug
  must not hide in both: the oracles of `eval/oracle/` and `run/check-evidence.sh`. A check of
  the shape of a workflow moves onto the Lean reader (`workflow pins`) and runs after the build,
  not before it. A row's tests are the cases that test what its Owns cell holds, with each new
  gate suite tagged `@[mitos_suite]` in its own file, not named in `docs/process.md`. Subtract before you add: a dead
  script goes in its own PR before the moves, and a row that moves a case deletes the old copy, and
  what only it used, in the same PR (#893, owner decision 4). The owner decided the rule on 9 Dec
  in the project thread ("Yes, all recommended calls" on the sandbox design and the Phase 3
  survey). Cheat cases stay in `eval/cheats/`.

**Questions for the owner, with the default the plan runs on until he answers.**

1. Which three pilot conventions? Default: GoImport, GhaUses and GoEnv.
2. May plugins import Mathlib? Yes, ruled on 7 Dec (ruling A), and on 8 Dec any pinned library,
   with no library policy (ruling F).
3. May models import Mathlib? Yes, ruled on 7 Dec, in the same words (ruling A), and widened on
   8 Dec (ruling F).
4. Is gate 8 the owner’s review on the model and corpus, with no new code? Yes.
5. Does `models.lock` pin the corpus and its triage, so each change needs owner review? Yes.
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
Since ruling F, rules 1 and 2 survive only as the plan's ordering notes below. `docs/process.md`
states neither, no check enforces either, and a brief carries a preference for a library's
definition or lemma, not rules. A change to an import rule is the owner's call.

He ruled on the import rules on 7 Dec, in the project chat and on a decision card, and on 8 Dec
(ruling F), and this plan assumes the rulings. They are lettered, so that rules 1 and 2 above
keep their numbers. In his words:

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
  Mathlib or Batteries has the lemma, a row prefers it to a proof of its own.
- **E.** Later on 7 Dec, widening D: "And i'd like to consider to use lib that they already prove
  for re-using them for prove in this project likes mathlib, batteries, cslib, l4yaml and another
  related prove." The plan reads this, not the owner's words, as: ruling D covers every proved Lean
  library, not only Mathlib. Adding a library to a pin is a manifest change that the owner merges
  (`docs/process.md`, Libraries). CSLib v4.36.0 joined the pin that way,
  in the PR of ruling F. The gate proofs that a pinned library already states are listed in #912
  (ML-C10), which continues #660 (ML-C9).
- **F.** On 8 Dec, after reading why #921 added a library pin and a library lint: "I'd not to add
  the policy to check the library check likes this. i'd like to treat we can use any library likes
  Mathlib, CSLib, Batteries and any related libs into everywhere of this mitos source code. i'd not
  to strict them likes this." So there is no library policy. Every place Lean is written,
  plugins and models included, may import every pinned library and use all its tactics and
  notation, and no check asks which library a file uses. The ML-C8 rows that built that fence are
  dropped: ML-C8a to ML-C8d (#704 to #707) and #921. P3-M1 keeps the one part the ruling still needs, the judging directory with the
  pinned packages (#919).

Every layer of the import table takes the same list of pinned libraries, `libraryRoots`
(`Imports.libraries_everywhere`, `lake exe mitos-gate imports --policy`). The table still says
which Mitos roots each layer reaches, so the spec never imports an implementation and a plugin
never imports the reference resolver. Gate 1 parses a judged plugin or model with the syntax of
the libraries it loads and follows their scoped syntax (`Lint.Context`), so a judged file may write
library notation and tactics. It bans the library terms and tactics that run code the file wrote or
close a goal with `sorry`, the toolchain and library forms that expand to a banned form (`∎`,
`stop`), and every library command off the closed list (`docs/process.md`, The
acceptance gate). Since P3-M1 (#919) the judging directory holds core's pinned
packages read-only (`Accept.judgeLake`), so a judged file may import a library. A model that imports
`Mathlib.Computability.*` or any CSLib module, which pulls `Mathlib.Tactic.Common`, reports its
accept time against exit criterion 7 (#953).
`run/` and `eval/` are outside `mitos-gate imports` and get the libraries through core's require.

**Where the two rules change rows and order.** These are ordering notes, not owner rules that
`docs/process.md` states.

1. From rule 2: #394 and #595 steps 1 and 2 come before P3-004 (item 3 above), which proves from their
   `Set.InjOn` forms, so nothing is proved twice.
2. From rule 1: P3-004's executable definitions sit in the spec. Its proofs use Init's
   `List.zipIdx_map_snd` and `List.nodup_range'` for ids that are positions, and lemmas read in
   Mathlib's source at v4.36.0 (rev fc4f59e, as `core/lake-manifest.json` pins): `Set.InjOn`
   (`Mathlib/Data/Set/Operations.lean:308`), and `List.inj_on_of_nodup_map` and
   `List.Nodup.map_on` (`Mathlib/Data/List/Nodup.lean:199`, `:195`).
3. From rule 2, outside Lean proofs: P3-002 moves `Score.GoMod.reads` and `readsToy` into the models
   before any new `reads` exists. P3-007 moves `Score.ingest` (once an unproved
   check that throws) onto `Run.admit` behind its anchoring check `Score.anchoredAt`
   (`ingest_eq_ok_iff`) before `run/` adds code. P3-016 deletes the
   hand-written key compare in `eval/diff/` once gate 7 compares keys.
4. From rule 1 and rulings B to F, in the gate and in plugins: the gate links Mathlib through #658
   (ML-C6, merged in #909). The refactors of existing gate proofs to the libraries are #912
   (ML-C10), not a Phase 3 row.
   P3-M1 (#919) gives the judging directory the pinned packages, so a pilot plugin or model may
   import a library. It merges before P3-013.
5. #595 step 7 lands after P3-015 (question 7). If the owner wants it first, the order is #651,
   #658, P3-M1, step 7, then the model rows.

## Tasks

| # | Task | Kind | Issue |
|---|---|---|---|
| P3-001 | CI first, one early `.github` PR. `accept-plugins.sh` takes each plugin and model from `examples/acme/accepted/*.json`: its `PLUGINS` array goes, and the check that `Plugins/` and the records match stays. `mitos-gate accept --all` replaced `accept-plugins.sh` (#1017). A record `accepted/<P>.json` names the model `Models.<P>.model` (the naming rule). One accept job per record, outside `checks`. The `run/` project: `lakefile.toml` (requires core, not `examples/acme`), `lean-toolchain`, `lake-manifest.json`, a stub `Main.lean` and a `test.sh` (a `lake test` driver replaced it, #933), in the 8 cache blocks, in the cache key that `mitos-gate workflow cache-key` checks (the two `run/` files join the hash list; the 6 cached paths stay, so `run/.lake` is not cached; the second copy in `LandPins.lean` retired with the Land writer) and in `bump-lean.sh`. CI builds `run/`, runs `lake --dir run test`, and fails when `run/` requires `examples/acme` (owner-gated: `.github/`, `gate/`) | ci | [#662](https://github.com/kitimark/mitos/issues/662) |
| P3-002 | What a model is judged on. `Models.GoMod.reads` and `Models.ToyRequire.reads`, with the `decide` theorems from `eval/score/Score/GoMod.lean`; the scorer calls them. Gate 0 and `lock-models` pin every file under `Models/`; lint and the layout check still read only `.lean` files. Corpora for ToyRequire (by hand) and GoMod (the 13 `eval/diff` cases, their `go mod edit -json` keys, and no triage line since #694). Cheat case `corpus_case_tamper`, rejected at gate 0. Records re-recorded (owner-gated: `gate/`, `eval/cheats/`, `docs/process.md`, `models.lock`) | model, gate | [#663](https://github.com/kitimark/mitos/issues/663) |
| P3-003 | The sandbox. `gate/MitosGate/Sandbox.lean` states the `author` and `worker` policies as data and builds each as a command (`mitos-gate sandbox author` launches it), on one `unshare` around the sandbox (the flags of `namespaced`, `gate/MitosGate/CheatsRun.lean:93`), the pinned `bwrap` and `prlimit`; `namespaced` stays unchanged. Its tests are the `lake test` suites `SandboxArgv` (#932), `SandboxProbes` and `SandboxAuthor`, and each move PR deletes the part of `gate/sandbox-test.sh` it replaces, then `gate/author-sandbox.sh` with the printer. No plugin runs (owner-gated: `gate/`) | gate | [#664](https://github.com/kitimark/mitos/issues/664) |
| P3-004 | Admission and evidence. `core/Mitos/Core/Spec/Run.lean`: `Mark`, `Reading`, `admit`, `graph`, `Admitted` and `EveryEdgeEvidenced`, with `admit_admitted`, `admit_wellFormed`, `admit_accounts`, `graph_evidenced` and `graph_keeps_edges` proved in the spec. A mark's key is read with `Span.text`; ids are positions. `graph_evidenced_impl` in `core/Mitos/Proofs/Run.lean`; `statements.lock` (owner-gated: `core/Mitos/Core/`, `statements.lock`) | spec | none yet |
| P3-005 | The worker. `gate/MitosGate/Worker.lean` writes the worker program into the judging directory (names from `_root_`, as the Challenge text does), builds it and runs it under `worker`. `mitos-gate extract select` and `extract run`, with the record check. `Suite.Extract`: on the 13 go.mod cases the gate's reading of the marks gives the GoMod model's facts, and after a one-byte plugin edit `extract run` exits 2 and names the plugin. A case of `Suite.Extract`, through `Sandbox.spawn` (write no script): a plugin over its time limit is stopped. Build and per-file time, 3 runs (owner-gated: `gate/`) | gate | none yet |
| P3-006 | Gate 7. `gate/MitosGate/Corpus.lean`, `GateId.corpus`, its call in `accept`, the gate-number parse in `gate/MitosGate/Cheats.lean` (`:764` takes 0 to 6), and the gates text in `docs/process.md`. Cheat cases `corpus_model_gap`, `corpus_missing`, `corpus_stale_triage`, `corpus_slow` and `runtime_diverges`. `Suite.Corpus` tests the corpus reader and the key compare. No record moves (owner-gated: `gate/`, `eval/cheats/`, `docs/process.md`) | gate | none yet |
| P3-007 | The runner, in `run/`. First `Score.ingest` moves onto `Run.admit`. `mitos-run graph` reads `run/repos.tsv` (each module's `go.mod` at its commit equals the GoMod corpus's copy under `examples/acme/Models/GoMod/Corpus/cases/`, which P3-002 makes byte-equal to `eval/diff/cases/*/module.mod`; the runner never reads `eval/diff/cases/`, so P3-016 can delete it), reads blobs, calls `extract` for each record, then `Run.graph Impl.resolve`, and writes `graph.md` and `graph.json`. `run/check-evidence.sh` re-reads each span with git and no Lean, so it stays a script on purpose. A `run/RunTest` suite builds a fixture git repository. Gives exit criterion 3 with fact counts, wall time and peak memory, 3 runs | tooling | none yet |
| P3-008 | Oracles: `eval/oracle/`, a Go module with `goimport` (`go/parser`) and `goenv` (`go/ast`), and `ghauses.py` (PyYAML, as `.github/scripts/gate-tests.test.py` uses). `refresh.sh` writes a corpus's `expected.tsv` | tooling | [#669](https://github.com/kitimark/mitos/issues/669) |
| P3-009 | #328 through gate 7. #694 fixed #328 before gate 7. Its first head reverts #694's change to the GoMod model and its golden files, and gate 7 rejects case `rsc-quote`. Its last head returns to `main`'s model, and gate 7 accepts. Records re-recorded at each head. Its issue is new, because #694 closes #328 (owner-gated: `models.lock`) | model | [#1147](https://github.com/kitimark/mitos/issues/1147) |
| P3-010 | Go lexer and the GoImport model: `Models/GoLex.lean`, Go tokens with byte spans (comments, strings, runes, identifiers); `Models/GoImport.lean`, a declarative `Holds` over tokens, `reads`, golden files, the adequacy module, and a corpus of sampled `.go` files plus hard cases (escapes, aliases, `import "C"`, build tags) (owner-gated: `models.lock`) | model | none yet |
| P3-011 | The GhaUses model: `Models/GhaUses.lean` over `Mitos.lines`, `reads` for `.github/workflows/*.yml` and `*.yaml`, golden files, the adequacy module and the corpus (owner-gated: `models.lock`) | model | none yet |
| P3-012 | The GoEnv model: `Models/GoEnv.lean` over `Models.GoLex`, `reads`, golden files, the adequacy module and the corpus (owner-gated: `models.lock`) | model | none yet |
| P3-013 | Pilot author: `Plugins/GoImport.lean` and `accepted/GoImport.json`, under the author brief | impl | none yet |
| P3-014 | Pilot author: `Plugins/GhaUses.lean` and its record, under the author brief | impl | none yet |
| P3-015 | Pilot author: `Plugins/GoEnv.lean` and its record, under the author brief | impl | none yet |
| P3-016 | One late `.github` PR. The differential run moves onto gate 7: `eval/diff/` keeps its Go adapter, `--refresh` and `mitos-diff pins`, which now use the GoMod corpus, and its compare, triage reader and `cases/` go. `mitos-diff pins` reads the corpus's licences (`licences/<case>/`). `pins.tsv` and `licences.tsv` stay, because `mitos-diff pins` and exit criterion 3 read them. Nightly: refresh each corpus with its oracle and fail on any change, run the graph on the pinned repositories, run `check-evidence.sh` (owner-gated: `.github/`) | ci | [#676](https://github.com/kitimark/mitos/issues/676) |
| P3-017 | `reports/phase-3-pilot.md`: the numbers of exit criterion 8 and the requirement list for the rule DSL | doc | none yet |
| P3-M1 | The judging directory gets the pinned packages, so a judged plugin or model that imports a library builds (#919). The comparator's sandbox sees core's built packages read-only, the author sandbox binds `core/.lake/packages` read-only, and the accepted record hashes `core/lake-manifest.json`, so a library bump on the same toolchain moves every record. An honest plugin that imports a library is accepted, and a cheat case that imports one is rejected at the gate its `expect` names (owner-gated: `gate/`, `eval/cheats/`) | gate | none: #919 covers it |

Each open row gets an issue in the Phase 3 milestone once this plan merges, and its status lives in
that issue and its PRs. Follow [Ordinary changes](../docs/process.md#ordinary-changes)
for routine work and the pilot requirements above for P3-013 through P3-015.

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
lane included, and one PR that touches `core/` merges at a time (`docs/process.md`,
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
  k933["#933, LT-6 (.github)"] --> p7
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
  ml6 --> m1
  m1 ==> a
  classDef A fill:#d1fae5,stroke:#047857,color:#111
  classDef B fill:#fee2e2,stroke:#b91c1c,color:#111
  classDef C fill:#fef3c7,stroke:#b45309,color:#111
  class ks1,p7,p8,a,p17 A
  class k282,k394,ks2,p1,p2,p3,p4,p5,p6,p9,p10,p11,p12,p16,m1,ml6,k651,k933 B
  class own,rev C
```

**Waves.** A row starts when every row it waits for has merged, the owner's merges included.

| Wave | Runs at once | Waits for |
|---|---|---|
| W0 | The owner's calls: this plan's merge, the questions above, the Phase 2 review and #651 (evidence from a real pin-only PR, or decline). The core lane: #394 (core, PR #638) and #282's spec PR (core, PR #641), both merged on 28 and 29 Nov | nothing |
| W1 | #595 step 1 (core). P3-002. P3-008 | #394 and #282's PR; the Phase 2 review and this plan's merge; this plan's merge |
| W2 | #595 step 2 (core). P3-001. P3-003 | step 1; this plan's merge and the Phase 2 review; this plan's merge and the Phase 2 review |
| W3 | P3-004 (core). P3-005. P3-010 | step 2 and the Phase 2 review; P3-002 and P3-003; P3-002 and P3-008 |
| W4 | P3-006. P3-007. #658 (ML-C6) | P3-005; P3-001, P3-004, P3-005 and #933; #651 done or declined |
| W5 | P3-011. P3-012. P3-M1 | P3-002 and P3-008; P3-010; P3-006 and #658 |
| W6 | P3-009. P3-016 | P3-006; P3-006, P3-007 and P3-008 |
| W7 | P3-013. P3-014. P3-015 | each its model, P3-006, P3-007 and P3-M1 |
| W8 | P3-017 | the three authors |

Without the library row, P3-009 would run in W5, the authors in W6, and P3-016 and P3-017 in W7.
P3-M1 takes P3-009's slot in W5, and P3-009 runs in W6 with P3-016. That leaves W6 one free
slot. Every author's waits (its model, P3-006, P3-007 and P3-M1) have merged by the end of W5, so
one author may take that slot, and the table keeps the three together in W7, beside no other row.
P3-017 moves to W8. #658 took W4's free slot and merged in #909.

The longest chain of dependencies, read over the Waits-for column, is W0's owner calls (this plan's
merge or the Phase 2 review), P3-002, P3-005, P3-006, P3-M1, the authors and P3-017: six rows on
waves W1, W3 to W5, W7 and W8, after W0. Four of its merges are the owner's, all trust-critical
gate PRs: P3-002, P3-005, P3-006 and P3-M1. P3-005 also waits for P3-003 in W2. The core chain,
#394 and #282's PR (merged), #595 steps 1 and 2, P3-004 and P3-007, has two waves of slack: P3-007
ends in W4, and the authors start in W7 (one wave, for an author that takes W6's free slot). The
chain P3-002, P3-010 and P3-012 ends in W5, so it has one wave. W4 had one free slot, since #282's PR left it, and #658 took it. So no model row moves
into W4, and the authors still wait for P3-M1.

**Paths.** A row writes only its Owns cell, its tests (Scope decisions, Tests), and any required
pilot evidence. It writes a path the owner keeps (`CLAUDE.md`,
"What stays with the user") only for its cell or its tests, and then the owner merges. "Shared
files" orders a path that two cells name.

| Row | Owns | Reads | Also must not touch |
|---|---|---|---|
| P3-001 | `gate/MitosGate/AcceptAll.lean` and `Suite.AcceptAll` (they replaced `accept-plugins.sh` and its test, #1017), the accept job, the `run/` steps and the 5 Lean cache blocks of `.github/workflows/ci.yml`, the cache blocks of `.github/actions/setup/action.yml`, `.github/scripts/bump-lean.sh` and its test, `gate/MitosGate/Workflow/CacheKey.lean`, `gate/MitosGate/Workflow/CiShape.lean`, `.github/scripts/gate-tests.test.py`, `.github/scripts/run-boundary.sh`, `gate/MitosGate/RunBoundary.lean` and `Suite.RunBoundary` (they replaced its static checks and its test, #1018), `gate/MitosGate/Workflow/NoCache.lean`, `run/lakefile.toml`, `run/lean-toolchain`, `run/lake-manifest.json`, `run/Main.lean`, `run/RunTest.lean` and `run/RunTest/` (replaced `run/test.sh`, #933) | `examples/acme/accepted/*.json`, `gate-test/MitosGateTest/Suite/WorkflowPins.lean`, `eval/diff/lakefile.toml` | `.github/workflows/nightly.yml`, the rest of `gate/`, `eval/`, `examples/` |
| P3-002 | the `reads` definitions in `examples/acme/Models/GoMod.lean` and `ToyRequire.lean`, `examples/acme/Models/GoMod/Corpus/` and `ToyRequire/Corpus/`, `examples/acme/models.lock`, `examples/acme/accepted/*.json`, `modelFiles` and the gate 0 lock check in `gate/MitosGate/Accept.lean`, one new case in `eval/cheats/`, `eval/score/Score/GoMod.lean`, the `reads` calls in `eval/score/Score.lean`, `copyLeanTree` in `gate/MitosGate/Util.lean`, the `lock-models` text in `gate/Main.lean`, in `docs/process.md` only the lock paragraph of "Lock files pin meaning" and the gate 0 cell of the gates table (the meanings of the cheat `expect` keys, `model_approved` and `lock_append` among them, live in `gate/MitosGate/Cheats.lean` and `CheatsRun.lean`) | `eval/diff/cases/`, `eval/diff/triage.tsv`, `eval/diff/licences.tsv`, `eval/diff/pins.tsv`, the network (the pin recipe) | each model's `Holds`, `examples/acme/Plugins/`, `eval/diff/` |
| P3-003 | `gate/MitosGate/Sandbox.lean`, `gate/MitosGate/SandboxCli.lean`, the `sandbox` case of `gate/Main.lean`, `gate-test/MitosGateTest/Suite/SandboxArgv.lean`, `SandboxProbes.lean` and `SandboxAuthor.lean`, `gate/author-sandbox.sh` and `gate/sandbox-test.sh` (deleted as their cases move) | the judging directory in `gate/MitosGate/Accept.lean` | `gate/MitosGate/Accept.lean`, `gate/MitosGate/Watch/`, the other cases of `gate/Main.lean` |
| P3-004 | `core/Mitos/Core/Spec/Run.lean`, one import line in `core/Mitos/Core/Spec.lean`, `core/Mitos/Proofs/Run.lean`, one line of `core/Mitos/Proofs/README.md`, `statements.lock` | `core/Mitos/Core/Graph.lean`, `core/Mitos/Core/Spec/Derivations.lean`, `core/Mitos/Proofs/Resolve/` | `core/Mitos/Core.lean` and what it imports, `core/Challenge/`, `core/comparator.json`, `core/Mitos/Impl/`, `examples/` |
| P3-005 | `gate/MitosGate/Worker.lean`, the judging-directory writer in `gate/MitosGate/Accept.lean` (factored, no change in behaviour), the `extract` case of `gate/Main.lean` | `gate/MitosGate/Sandbox.lean`, `examples/acme/` | `gate/MitosGate/GateId.lean`, `gate/MitosGate/Watch/`, the other cases of `gate/Main.lean` |
| P3-006 | `gate/MitosGate/Corpus.lean`, `gate/MitosGate/GateId.lean`, the gate 7 call in `gate/MitosGate/Accept.lean`, the gate-number parse in `gate/MitosGate/Cheats.lean`, new cases in `eval/cheats/` and each strengthened `expect` line it lists, the gates table but its gate 0 cell (P3-002's), the gate 7 and 8 text and the sentence on them under "What gate 6 does not show" in `docs/process.md` | `gate/MitosGate/Worker.lean`, `examples/acme/Models/*/Corpus/` | `examples/acme/Models/`, `examples/acme/models.lock`, `eval/diff/` |
| P3-007 | all of `run/` but `run/lean-toolchain`, `ingest` in `eval/score/Score.lean`. A new require in `run/`, or a key or value of `run/lakefile.toml` outside the schema of `mitos-gate run-boundary` (`gate/MitosGate/RunBoundary.lean`), needs a `gate/` change, which the owner merges | `core/Mitos/Core/Spec/Run.lean`, the worker protocol, `eval/diff/pins.tsv` and `licences.tsv`, `examples/acme/Models/GoMod/Corpus/` | `examples/acme/`, `gate/`, `core/`, `.github/` |
| P3-008 | `eval/oracle/` | `eval/diff/Diff/Go.lean`, `.github/scripts/install-go.sh` | `eval/diff/`, `examples/acme/` |
| P3-009 | `examples/acme/Models/GoMod.lean`, `examples/acme/Models/GoMod/`, `examples/acme/models.lock`, `examples/acme/accepted/*.json`, `examples/acme/Plugins/GoMod.lean` only if its proof breaks | #328, #694, `eval/diff/cases/rsc-quote/` | `examples/acme/Models/ToyRequire*`, `eval/diff/` |
| P3-010 to P3-012 | `examples/acme/Models/<M>.lean` and `examples/acme/Models/<M>/`, with `Models/GoLex.lean` in P3-010; `examples/acme/models.lock`, `examples/acme/accepted/*.json` | `eval/oracle/`, `core/Mitos/Core/Lines.lean`, `examples/acme/Models/GoMod/`; `Models/GoLex.lean` in P3-012 | `examples/acme/Plugins/`, the other models (a lexer change is its own model PR) |
| P3-013 to P3-015 | `examples/acme/Plugins/<P>.lean`, `examples/acme/accepted/<P>.json` | `examples/acme/Models/<M>*`, `core/Mitos/Core/` | `examples/acme/Models/`, `examples/acme/models.lock`, `eval/cheats/`, the other plugins |
| P3-016 | `.github/workflows/nightly.yml`, the differential step of `.github/workflows/ci.yml`, `eval/diff/` | every row | `examples/acme/` |
| P3-017 | `reports/phase-3-pilot.md` | the author attempts' PRs, CI runs and journals, the run outputs | everything else |
| P3-M1 | the judging-directory writer, `runComparator` and the record writer in `gate/MitosGate/Accept.lean`, `AuthorPaths.fixedBinds` in `gate/MitosGate/Sandbox.lean`, new cases in `eval/cheats/`, `examples/acme/accepted/*.json`, the gate 2 cell of `docs/process.md` and its Libraries line on the judging directory's Lake files (#919; `Accept.judgeManifest` has since become `Accept.judgeLake`) | `core/lake-manifest.json`, `core/lakefile.toml` | `core/`, `.github/`, `gate/MitosGate/Lint.lean` |

**Shared files.** These rules keep parallel rows apart with no change outside `plan/`.

1. **Generated files** (`statements.lock`, `examples/acme/models.lock`, `accepted/*.json`). No merge
   or rebase regenerates them. A row that moves their inputs regenerates them at its head after its
   last rebase, never by hand. A record hashes the plugin, `models.lock`, the plugin-surface
   closure of `core/` (`gate/MitosGate/Accept.lean:299-301`), the two generated Challenges and the
   toolchain (`writeRecord`, `:700-712`). So P3-004 and P3-006 move no record, and P3-002, P3-009,
   every model row, #282's PR, a toolchain bump and P3-M1 (once, when the record gains the manifest's
   hash) move every record.
2. **The models lane.** P3-002 and P3-009 to P3-012 change `models.lock`, as does every model fix.
   They merge one at a time, and the later one rebases and regenerates.
3. **The core lane.** P3-004 shares `core/` and `statements.lock` with #282's PR (#641) and the
   Mathlib track (#394 as PR #638, #595). One core PR merges at a time, and the second of two to merge
   rebases and regenerates `statements.lock`. #641 and #638 merged on 28 and 29 Nov. #595
   steps 1 and 2 follow them, P3-004 follows step 2, and steps 3 onward come after P3-004.
4. **The gate lane.** P3-002, P3-005, P3-006 and P3-M1 edit
   `gate/MitosGate/Accept.lean` in that order, and P3-M1 edits `gate/MitosGate/Sandbox.lean` after
   P3-003. P3-003 and P3-005 add cases
   to `gate/Main.lean`, beside the `watch` arm that P2-013 added. The
   open Watch rows that edit `gate/` (P2-016 to P2-022) write `gate/MitosGate/Watch/`
   and `WatchCli.lean` and no `Main.lean` case, and #595 step 6 also
   edits `gate/`.
5. **`eval/score/Score.lean` and `docs/process.md`.** P3-002 edits the `reads` calls and, in
   `docs/process.md`, only the lock paragraph of "Lock files pin meaning" and the gate 0 cell of
   the gates table. The meanings of the cheat `expect` keys, `model_approved` and `lock_append`
   among them, live in `gate/MitosGate/Cheats.lean` and `CheatsRun.lean`.
   P3-007 moves `ingest`, and P3-006 edits the rest of the gates text, rebased onto P3-002.
   #369's rule text is elsewhere.
6. **`eval/cheats/`.** New case directories collide with nothing. An existing `expect` line changes
   only as a strengthening, such as `comparator_only=accept` to `reject@7`, which the PR lists.
7. **Two copies of the go.mod cases and their triage** live from P3-002 to P3-016: the GoMod corpus
   and `eval/diff/`. #694 removes the #328 lines before P3-002 makes the first copy, and P3-016
   deletes the second copy.
8. **`.github/`, `tasks/`.** Only P3-001 and P3-016 write
   `.github/`, and `gate/` is the owner's, so a new dependency of the runner, or a `run/lakefile.toml` key outside P3-001's
   schema, is the owner's merge. Pilot attempts write no shared file: each attempt's numbers go
   in its PR and the pilot report.

**Who decides.**

- **A, an agent carries and merges it:** P3-007, P3-008, P3-013 to P3-015, P3-017, and #595 step 1.
- **B, the owner merges it, and its agent stops at green:** P3-002 (`gate/`,
  `eval/cheats/`, `docs/process.md`, and `models.lock`); P3-004 (spec);
  P3-009 to P3-012 (`models.lock`); P3-003 and P3-005
  (`gate/`); P3-006 (`gate/`, `eval/cheats/`, `docs/process.md`); P3-M1 (`gate/`,
  `eval/cheats/`); P3-001 (`.github/`, `gate/`) and P3-016 (`.github/`). That is 12 owner merges,
  plus #595 step 2 and #658
  (#282's PR, #641, and #394, #638, merged already; #651's guard merged in #769, so it is no merge
  to come).
- **C, an owner decision comes first:** this plan's merge; the Phase 2 review; the questions above;
  every triage line; each model fix after a counterexample; the scale trigger, if P3-007's numbers
  pass it; an unclear licence of a corpus file or a pinned repository.

**Optional delegation brief.** Use the row’s scope and dependencies.

```text
Goal: <Phase 3's goal, one line>. Task: <row>, issue #<n>: <the row's text>.
Role: responsible implementer.
Start: worktree at main <sha>, after <the rows it waits for> merged.
Owns: <Owns cell> and its tests.
Reads: <Reads cell>. Writes nothing else.
Libraries: any pinned library, in any file, with all its tactics and notation (ruling F,
  docs/process.md, Libraries). Prefer a library's lemma to your own proof (rulings D and E).
  Never add an import of a Mitos root that the import table forbids. A new pin is a manifest
  change that the owner merges.
Gate before each push, the lines the change can affect (docs/process.md, "What runs where"):
  lake build && lake test && lake exe mitos-gate imports && lake exe mitos-gate lock --check
  cd core && lake check && lake comparator --paranoid
  lake exe mitos-gate accept --all --record
  lake exe mitos-gate cheats <new or edited cases>
  lake --dir run build && lake --dir run test && .github/scripts/run-boundary.sh
Done when: <observable result>; generated files regenerated at the head; PR says Closes #<n>;
  gate green at the head; every bot thread answered.
Stop and report when: an edit falls outside Owns; a statement or a model looks false
  (counterexample, model issue); a theorem, gate, cheat case or expect line would weaken.
Budget: <iterations> iterations, <hours> h wall; when it runs out, a stuck report.
PR: linked issue, runnable command, result and failure case. No session link or ID.
Author rows also: you did not write <M>; do not read eval/cheats/ or other plugins. Run every
  lake command as a normal user ("The author's normal user", below). Each iteration is one
  lake exe mitos-gate sandbox author accept --workspace examples/acme --plugin <P> --model <M> --keep;
  --paranoid at the end, --record last. A key mismatch at gate 7 is a model gap: open
  a model issue with the case, the key and a golden file, and stop (counterexample). Budget 40
  accept runs and 6 h (no prior number). Report failures by gate and tokens.
  Close every attempt, including stuck and counterexample without a plugin change, with its
  iterations, wall time, outcome and tokens (.claude/scripts/usage-sum.sh --tokens over its
  journals) in the PR, or in the issue when there is no PR. P3-017 copies them into the pilot
  report (#677).
```

**The author's normal user (P3-013's design, #673; P3-014 and P3-015 reuse it).**
`mitos-gate sandbox author`, `Sandbox.spawn` and `Worker.launch` refuse root, so `accept`,
`cheats` and `lake test` need a normal user, and the agent containers run the session as root
(`tasks/P3-003-sandbox.md`, contract items 7 and 8). The session keeps its own user, its
credentials and its transcript, as question 8's default says, and runs Lean as a second user
with an empty environment. Only the Lean code is confined: the rule not to read `eval/cheats/` or
other plugins stays an instruction.

1. **A session that is not root** (`id -u` is not 0), such as an owner's machine or a CI runner,
   runs every command itself, and items 2 to 4 do not apply.
2. **Setup, once per host and before attempt 1, as the session's user.** Setup is not an attempt
   and counts toward no attempt's numbers; a host where a step fails is a blocked report, not a `stuck` attempt.
   - Install the pinned `bwrap` (`.github/scripts/install-bubblewrap.sh`), and add the user:
     `useradd --create-home --shell /bin/bash mitos-author`. It has no password, no group of
     the session's and no credential.
   - Install elan where both users read it, `ELAN_HOME=/opt/elan .github/scripts/install-elan.sh`,
     then the pinned toolchain, `ELAN_HOME=/opt/elan /opt/elan/bin/elan toolchain install
     "$(cat lean-toolchain)"`, and set `TC` to that toolchain's `lean --print-prefix`. The author
     user runs `$TC/bin`'s `lean` and `lake` directly, with no elan and no write under `/opt/elan`.
   - Clone the repository at the row's start commit into `W=/home/mitos-author/mitos`, and let
     git work there as the session's user: `git config --global --add safe.directory "$W"`.
   - Fetch what Lake needs from the network while the session's user still has it: `lake env
     true` in `$W` and in `$W/core` loads each workspace, which clones the pinned packages.
   - Check the host: `as_author unshare --user --map-current-user true` exits 0 (item 3).
3. **Every `lake` command runs as the author user,** through one shell function. It first gives
   back what the session's user wrote in `$W` (edits and commits), then runs the
   command from `$W` with only `HOME`, `PATH` and `TMPDIR` set, so no token, proxy or other
   variable of the session reaches a build:

   ```bash
   as_author() {
     find "$W" ! -user mitos-author -exec chown -h mitos-author: {} +
     runuser -u mitos-author -- env -i HOME=/home/mitos-author PATH="$TC/bin:/usr/bin:/bin" \
       TMPDIR=/tmp bash -c 'cd "$1" && shift && exec "$@"' as_author "$W" "$@"
   }
   as_author lake exe mitos-gate sandbox author accept --workspace examples/acme \
     --plugin <P> --model <M> --keep
   ```

   The first `as_author lake exe mitos-gate ...` builds the gate and core outside the sandbox,
   as `lake exe` does for every caller. The scratch directory goes under `/tmp`, which overlaps
   neither the repository nor a fixed bind. A build that needs to fetch means setup missed a
   package: repeat the fetch of item 2 as the session's user, then the command.
4. **The session's user does the rest:** it edits the plugin, runs git and opens the PR, with its
   own credentials. After setup it runs no `lake` in `$W`, because a file it builds there stays
   its own until the next `as_author`. Its transcript stays its own, so the attempt's tokens come
   from it as for any other session (`.claude/scripts/usage-sum.sh --tokens`).

**The GhaUses and GoEnv authors (P3-014's design, #674, and P3-015's, #675).** Each row runs the
author brief with `<P>` and `<M>` as below, and the normal user above. Facts were read at `main`
b07a1fb, with issue states over REST on 15 Dec: every row both wait for is closed (#665, #667,
#668, #671, #672, #678, #679, #1010, #1011, #1016, #1017 and #147). Neither design says how to
write the plugin or its proofs, because that work is what the pilot measures.

1. **Shared setup.** Items 2 to 4 above apply once per host. When two authors run on one host at
   once, each clones into its own `W=/home/mitos-author/mitos-<row>` (such as
   `mitos-P3-014`) and fetches Lake's packages there, and only one of them runs an `as_author`
   build at a time (`CLAUDE.md`, Working rules). Each row numbers its own attempts from 1.
2. **P3-014, GhaUses.** `<P>` is `GhaUses` and `<M>` is `Models.GhaUses.model`, read over
   `.github/workflows/*.yml` and `*.yaml`. The model states `Holds` as `Reads`, an inductive
   relation over its own line reader `step`, and it exports `facts` with `reads_iff`
   (`Reads st ls f ↔ f ∈ factsFrom st ls`) and `facts_anchored`. So a plugin may take its facts
   from the model, which the import table allows (a plugin imports `Mitos.Core` and `Models`).
   That is the case the plan's scope decision "Three declarative pilots" says measures nothing.
   This row runs on the model as merged, with no rule against using its definitions, since no
   gate would check one. The PR says whether `run` uses the model's
   `facts`, `factsFrom` or `step`, and P3-017 reports GhaUses as the case of a model that
   computes its facts. If the owner wants a declarative GhaUses first, that is a model PR on the
   models lane before attempt 1, and every attempt starts after it.
   Gate 7 judges the 28 cases of `Models/GhaUses/Corpus/` (13 real workflow files, 15 hand-made),
   101 expected keys and 5 `missing` triage lines of #985 (anchor, block scalar, folded value and
   flow collection). Every triage line must be used, so a plugin that reads one of those forms
   fails gate 7 as well as soundness. #985's two gaps outside the corpus (a double-quoted escape or
   `''`, and a plain scalar over more lines, where the model's fact is wrong) are not in any case,
   so gate 7 does not see them. #985 already tracks them, and the author opens no issue for them.
   The PR reports corpus agreement (cases equal to `expected.tsv` with no triage line, and the 5
   triaged keys), input coverage (the `uses:` forms the plugin reads and the #985 forms it does
   not), and graph coverage on its own line: no model provides `gha-uses`, so `mitos-run graph`
   prints its facts on the pinned repositories and no edge from them.
3. **P3-015, GoEnv.** `<P>` is `GoEnv` and `<M>` is `Models.GoEnv.model`, read over `*.go`.
   The model states `Holds` as an `EnvCall` at a position of `Models.GoLex.tokens`, with no list of
   facts, so the author finds the positions itself. `GoLex` proves where each token sits
   (`mem_tokens_anchor`, `plain?_anchor`) but has no lemma that token starts increase, which
   `InFileOrder` needs in some form. A lemma the plugin needs about the lexer goes in the plugin's
   own file. Moving it into `GoLex` is a model PR, not this row's, and a plugin cannot import
   another plugin, so P3-013's own lemmas are not shared. P3-017 lists that duplication as a
   requirement for the rule DSL. Gate 7 judges the 23 cases of `Models/GoEnv/Corpus/` (6 real
   Go files, 17 hand-made), 38 expected keys and 6 triage lines of #997: 4 `missing` (an escape,
   a parenthesised argument or callee) and 2 `extra` (a shadowed `os`). A plugin equal to the
   model passes with them. The PR reports facts per case, the #997 differences as the triage
   lines they use, and the author's effort (iterations, wall time, tokens, the failing gate of
   each `accept`), each apart from resolved relationships: no model provides `env`, so the graph
   gains facts and no edge.
4. **Neither row blocks #1122** (closed) or the other authors. Each feeds #677 through its
   attempts' numbers, and its outcome (`merged`, `stuck` or `counterexample`) counts toward exit criterion 4.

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
