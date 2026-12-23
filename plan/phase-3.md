# Phase 3: agent-written extractors on real repos

**Goal:** an agent writes a plugin for a model the owner reviewed, inside a sandbox. Only the full
gate accepts it: gates 0 to 7 by machine, and gate 8 as the owner's review of the model. Mitos then
runs every accepted plugin on pinned real repositories, through one sandboxed worker, and prints a
graph. Every edge carries its chain of facts, and every fact names its repository, commit, path,
byte span and text. Three new conventions are the pilot, and what their authors needed becomes the
requirement list for the Phase 4 rule DSL.

The draft and its decisions are in [#610](https://github.com/kitimark/mitos/issues/610); this plan
merged in #616. The work is the issues of the
[Phase 3 milestone](https://github.com/kitimark/mitos/milestone/11), and their status lives there.
This file keeps the phase's goal, exit criteria, scope rulings and the pilot author brief. Its task
table, wave schedule and path lists are in git history at 0a2c943.

**Approval update (#1124).** The label no longer gates CI. The Phase 3 owner model review,
independent model authorship and sandboxed author evidence remain part of the experiment.
Historical decisions below that name the label describe the policy at the time.

**Observation update (#1316).** Typed observations replaced the marks and facts that this plan
describes. A mark is now a type with named fields, each with its span. The model's `types` declares
the scope and how a key is made. `CompleteWrt` asks for each occurrence, not for each key, and gate 7
compares types and field texts. Version 3 of graph.json holds the observations, and `expected.tsv` and
`triage.tsv` have the columns in the [oracle contract](../eval/oracle/README.md). `Mitos.InFileOrder`
is now `List.Pairwise (Mitos.Before M.types)`, stated in `Mitos.Anchored`. In the GhaUses
model `entriesFrom` replaced `factsFrom`, and `observations_read` replaced `facts_anchored`. Decisions
below keep the words of their time.

**Exit criteria**

1. **Gates 0 to 7.** `lake exe mitos-gate accept --all --judge` accepts every plugin in
   `examples/acme/Plugins/` through gates 0 to 7 with `--paranoid`, in the `accept` lane. In the
   `cheat-shard` lanes, `mitos-gate cheats --shard k/3` gives each new gate 7 case the verdict of
   its `expect` (`cheat_run` in `.github/scripts/ci-lane.sh`), and `prove` aggregates the shard
   logs (`mitos-gate cheats aggregate`, in the same script's `prove`).
2. **The run spec.** `cd core && lake check` and `lake exe mitos-gate manifests` pass with
   `core/Mitos/Core/Spec/Run.lean`, and `Mitos.Proofs.graph_evidenced_impl` has
   standard axioms only. `lake exe mitos-gate core --paranoid` passes with the contract unchanged.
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
   writes outside its scratch directory, reads the caller's environment,
   loops, or passes its per-process memory limit.
5. **A model bug through gate 7.** With #694's change to the GoMod model reverted and no triage
   line, gate 7 rejects GoMod on case `rsc-quote` (#328). With `main`'s model, gate 7 accepts it.
   Both CI runs are linked in P3-009's issue. Each gap a pilot finds is a model issue.
6. **Attempt numbers.** The pilot report gives every author attempt, at least 3, with its
   iterations (its `accept` runs), its wall time in minutes, its outcome (`merged`, `stuck`,
   `counterexample` or `abandoned`) and its token measurement under
   [Pilot attempts](../docs/process.md#pilot-attempts). Any provider qualifies. Record output
   plus cache-read tokens when measured, or `unavailable` and the reason. Link each attempt's
   PR or issue and relevant CI run. There is no separate run record.
7. **CI time.** Every job of `ci.yml`, the `accept` lane included, finishes within its
   `timeout-minutes` on 5 consecutive runs of `main` (`gh run list --workflow ci.yml --branch main
   --limit 5`). #902 replaced the `checks` job and the per-record accept jobs that this line
   first named with `build` and one `lane` job per lane.
8. **The pilot report.** `reports/phase-3-pilot.md` *(new)* gives, for each attempt of each
   convention, the iterations, wall time and tokens of item 6 and the gate of each failed `accept`
   run, and ends with the requirement list for the rule DSL.

## Scope decisions

- **Scope: option C of #610 (the owner, 28 Nov,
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
  holds the real tool's output, as `eval/diff/` does today. The owner merges every change under
  `examples/acme/Models/`, so a change to what gate 7 expects needs owner review. (Until #1399
  removed it, `models.lock` also pinned every file there.) Each model also declares
  `reads : String → Bool`, which the owner reviews with `Holds`.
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
  `mitos-gate extract`, which runs a plugin only when gates 0 and 1 pass on it. `extract run` hands
  one sandboxed worker process many files in turn (`Worker.runFiles`); each file keeps its own time
  limit and output cap, and a file that its batch cannot settle runs again in a process of its own.
  (Until the acceptance records left
  Git, it also compared a record of gate 0's inputs with `accepted/<P>.json`.) The worker prints marks (fact kind, identity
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
  the `author` policy, with no network, none of the caller's environment, writes only to a scratch
  directory, and per-process time and memory limits. That confines the Lean code, not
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
  code: the Go oracles, a JavaScript action, a shell script under test. An outside
  checker stays non-Lean on purpose, because it checks Lean's results from outside and one bug
  must not hide in both: the Go oracles of `eval/oracle/` and `run/check-evidence.sh`. GhaUses is
  the exception, by the owner's decision: its oracle is the vendored L4YAML, so nothing outside Lean
  checks it (`eval/oracle/README.md`, GhaUses). A check of
  the shape of a workflow moves onto the Lean reader (`workflow pins`) and runs after the build,
  not before it. An issue's tests are the cases that test what its scope holds, with each new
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
5. Does `models.lock` pin the corpus and its triage, so each change needs owner review? Yes. The
   lock was later removed. The owner still merges a change to them (`docs/process.md`).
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
Since ruling F, rules 1 and 2 survive only as ordering notes, now done. `docs/process.md`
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

## The corpus format


This is the Phase 3 format. #1316 replaced the columns of `expected.tsv` and `triage.tsv`; the
[oracle contract](../eval/oracle/README.md) has the present ones.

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

## The pilot author brief

Fill it from the issue. The author rows are P3-013 to P3-015 (#673 to #675).

```text
Goal: <Phase 3's goal, one line>. Task: <row>, issue #<n>: <the issue's text>.
Role: responsible implementer.
Start: worktree at main <sha>, after <the issues it waits for> closed.
Owns: <the paths the issue names> and their tests.
Reads: <what the issue lists as read>. Writes nothing else.
Libraries: any pinned library, in any file, with all its tactics and notation (ruling F,
  docs/process.md, Libraries). Prefer a library's lemma to your own proof (rulings D and E).
  Never add an import of a Mitos root that the import table forbids. A new pin is a manifest
  change that the owner merges.
Gate before each push, the lines the change can affect (docs/process.md, "What runs where"):
  lake build && lake test && lake exe mitos-gate imports && lake exe mitos-gate manifests
  (cd core && lake check) && lake exe mitos-gate core --paranoid
  lake exe mitos-gate accept --all --judge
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
  --paranoid at the end. A key mismatch at gate 7 is a model gap: open
  a model issue with the case, the key and a golden file, and stop (counterexample). Budget 40
  accept runs and 6 h (no prior number). Report failures by gate and tokens.
  Close every attempt, including stuck and counterexample without a plugin change, with its
  iterations, wall time, outcome and token measurement (docs/process.md, Pilot attempts)
  in the PR, or in the issue when there is no PR. P3-017 copies them into the pilot
  report (#677).
```

**The author's normal user (P3-013's design, #673; P3-014 and P3-015 reuse it).**
`mitos-gate sandbox author`, `Sandbox.spawn` and `Worker.launch` refuse root, so `accept`,
`cheats` and `lake test` need a normal user, and the agent containers run the session as root
([P3-003's design](https://github.com/kitimark/mitos/blob/0a2c943/tasks/P3-003-sandbox.md), contract items 7 and 8). The session keeps its own user, its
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
   its own until the next `as_author`. The session keeps any usage data outside the sandbox
   and reports it under [Pilot attempts](../docs/process.md#pilot-attempts).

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
