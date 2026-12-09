# How Mitos is built: loops, checks and observation

This document is how work on Mitos is planned, done, checked and observed, for people and AI
agents alike. One rule sits under everything else:

> **People review statements. Machines check proofs. Metrics decide when a phase is done.**

Agents write code and proofs; people approve what those proofs mean. Most rules here are enforced
by a check: section 3 gives the command that runs each one and what its failure prints, so run the
command rather than reread the rule. Which agent does what, on which model, and what stays with
the owner (spec approval, trust infrastructure, plans) are in
`.claude/skills/kitimark-mode/SKILL.md` (`.agents/skills/kitimark-mode/SKILL.md` on other hosts),
which `CLAUDE.md` loads in every session.

## 1. Five loops

| Loop | Speed | Driven by | Done when |
|---|---|---|---|
| L0 Inner | seconds | builder agent with lean-lsp-mcp | Lean reports no errors and no `sorry` |
| L1 Task | hours | one builder agent | the local checks in What runs where pass, within the task budget |
| L2 Integration | per PR | CI, plus the owner on trusted paths | `gate` green at the head, review threads answered |
| L3 Nightly | daily | `.github/workflows/nightly.yml` | scorecard shows no regression and no tripwire |
| L4 Phase | weeks | owner | the phase's exit criteria are met on the scorecard |

## 2. How to work

### Two PRs per feature: statements first

- **Spec PR** (small, the owner reviews it): statements as `Prop` definitions in
  `Mitos.Core.Spec`, such as `Mitos.Spec.Sound : Resolver → Prop`, never theorems with `sorry`;
  adequacy theorems (`Mitos.Core.Spec.Adequacy`) that obviously wrong implementations fail, so a
  later edit that weakens a statement stops one of them proving; **the Challenge**
  (`core/Challenge/*.lean`), the exact theorems the implementation must prove, with `sorry` holes
  and outside the default build, so `lake check` never sees them; the regenerated
  `statements.lock`; and task files with budgets.
- **Impl PR** (large, machine-checked): `Mitos.Impl.*` and `Mitos.Proofs.*`, outside the locked
  namespace, so it changes no spec file. `cd core && lake comparator` checks that the proofs state
  exactly what the Challenge states.

A spec path needs the owner's `spec-approved` label: `statements.lock`, a `models.lock`,
`core/Mitos/Core.lean`, `core/Mitos/Core/`, `core/Challenge/`, `core/comparator.json` and the pins
(see Libraries). CI cannot tell a spec PR from an impl PR, so keeping spec changes out of an impl
PR is a review rule.

### The task file

Every unit of work is a file in `tasks/`, written from `tasks/TEMPLATE.md`. A plan row's task file
also holds the row's design in the template's Design block, written once when the plan lands, in
its own PR after an attack pass (`.claude/skills/kitimark-mode/references/root.md`, Plan-time
designs).

### Roles

| Role | Who | May write | May not write |
|---|---|---|---|
| Owner | person | statements, models, lock files, phase plans; merges trusted paths | — |
| Orchestrator | agent, the session the owner talks to | task choice, agent briefs, merges of verified PRs, catch-ups on GitHub (section 4) | any repository file, which it hands to other agents |
| Planner | agent | task files; draft statements, submitted as a spec PR | proofs, gate, eval |
| Builder | agent (a few in parallel) | code and proofs inside the task's `touches` | statements, lock files, `gate/`, `gate-test/`, `eval/`, models, an outside agent's PR branch |
| Implementor | outside agent (Codex, Cursor or another) building a task's issue | code and proofs inside the task's `touches`, its own PR's branch and body, replies on its PR's review threads, the task file, the run log, and its PR's one `follow-up` issue with that label (`pre-pr-review`) | a milestone description; the owner's assignment on any item; labels |
| Red team | agent | new cases in `eval/cheats/`, counterexamples | anything merged into trusted code |
| Verifier | agent that did not write the PR, spawned only when the orchestrator judges a second look useful | findings on one PR head, each blocking or minor | the code it checks |
| Evaluator | CI and nightly job | scorecards, logs | — |
| Reviewer | agent, advisory only | PR comments, on code with comments stripped | approvals |

Agents pick tasks, open PRs and merge implementation PRs on their own once CI is green on the
PR's head: `gate` and every other required check. No verdict, PASS, reviewer of a given model or
effort, or claim of which model wrote the code is required. The owner merges every PR that needs
`spec-approved` or touches a path the owner keeps (`.claude/skills/kitimark-mode/SKILL.md`, What
stays with the user). `main` is protected: changes arrive by pull request with `gate` green, and
`.github/CODEOWNERS` shows the owner each PR on a trusted path.

### Rules for the inner loops (L0, L1)

- **Budget.** Each task has an iteration, wall-clock and token budget. When it runs out, the
  agent writes a stuck report (goal state, what it tried, best hypothesis) and stops. A `sorry`
  never reaches `main`.
- **Escalation ladder.** Hint (a lemma or an approach) → automation (`grind`, `decide`, hammer)
  → stronger model → pair with a person → split the task → revisit the statement.
- **Counterexample exit.** If the agent finds a counterexample to a statement (checked with
  `decide` or Plausible), it stops and opens a spec issue with it. That is a success: it found a
  bug in a statement or a model. Rewriting the statement itself is never allowed.
- **Parallelism.** At most about three builders at once. Tasks that touch `core/` run one at a
  time, because proofs there depend on each other and proof merge conflicts are expensive.

### Libraries

Any pinned proved library may be used anywhere in Mitos's Lean source, with all its definitions,
lemmas, tactics, notation and attributes. The owner, 8 Dec 2026: "i'd like to treat we can use
any library likes Mathlib, CSLib, Batteries and any related libs into everywhere of this mitos
source code. i'd not to strict them likes this." The pinned libraries are `Init`, `Std` and the
packages of the root `lake-manifest.json`: Batteries, Mathlib, CSLib, Aesop, Qq, Plausible,
ProofWidgets, ImportGraph, LeanSearchClient and Cli. Every layer of the import table
(`gate/MitosGate/Imports.lean`, `lake exe mitos-gate imports --policy`) takes all of them
(`Imports.libraries_everywhere`), and `Suite.Imports` of `lake test` fails when a pinned package is
not a root. The table's other roots are the Mitos roots each layer reaches, the toolchain's `Lean`
modules for the gate, and the vendored L4YAML in its seam. Prefer a library's definition or lemma
to a new one. No check asks which library a file uses (#1050 tracks a report-only one), so the PR
owner applies the reuse lens before its PR opens: for each new `theorem` or `lemma` under
`core/Mitos/Proofs/` and `core/Mitos/Core/`, it runs `exact?`, `apply?` and `rw?` on the statement
and on each `have`, and the PR body records the library lemma used, or one line on why none fits.
A finding blocks only when a one-line `exact?` closes a goal that the PR proves by hand in more
than a few lines (#1048). A library's tactics run while a file
elaborates, and the kernel, axiom and comparator checks apply to the proofs they produce as to
any other. The core permits only the axioms in `core/comparator.json` (`propext`, `Quot.sound`,
`Classical.choice`), so a lemma that needs `native_decide` fails there.

- **A new pin is a manifest change that the owner merges.** It adds a `[[require]]` to
  `core/lakefile.toml`, which changes every workspace's `lake-manifest.json`, so it needs
  `spec-approved`, as a pin move does, and it adds the package to `libraryRoots`. Mathlib's and
  CSLib's revs are set once, in `core/lakefile.toml`, and every workspace shares
  `core/.lake/packages`. A PR that moves `lean-toolchain`, `core/lakefile.toml` or a
  `lake-manifest.json` needs `spec-approved`, and it rechecks `Lint.libraryWords` and
  `Lint.bannedKinds` against the new library syntax, that no library macro expands an attribute
  of `Lint.Attribute`, that no library syntax, macro or elaborator takes a
  command kind of `Lint.TopCommand`, and `Lint.parserOptions` against the options the new parser reads. Adding
  vendored code (`gate/vendor/` and its `MANIFEST`) is an owner-merged PR too, and it needs its own
  provenance check, since `.github/scripts/vendor-provenance.sh` checks the L4YAML vendor only.
- **Judged plugins and models keep gate 1's anti-cheat bans** on running their own code at build
  time, and those bans also cover the library spellings of it. A plugin or a model may also apply
  only the attributes `Lint.Attribute` lists, a closed list, since an attribute can run the
  declaration it tags (#946), and write only the top-level commands of another closed list,
  `Lint.TopCommand`, since a command can declare syntax or run code the file wrote (#461). A judged
  file is a `module` (#964). Gate 1 parses it with the syntax of the toolchain and of every library
  module Lean loads for it: its imports, and what they import with `public import`, through the
  core and model files as through the libraries (`MitosGate.Loaded`). It follows the scoped syntax
  that `open`, `namespace`, `section` and `end` turn on, and runs all its other rules. It bans the library terms and tactics that run code the file wrote or close
  a goal with `sorry`, the toolchain and library forms that expand to a banned form (`∎`, `stop`),
  and every library command but two (gate 1 in The acceptance gate). Mathlib's
  `irreducible_def` is allowed in plugins (the owner, 8 Dec 2026): it adds no axiom, and the code
  that runs is the real value. So is Mathlib's `sudo set_option`, which sets an option to a
  literal, as `set_option` does. A model may write neither, since neither is one of the commands a
  model may hold. Gate 2's built check (#461) reads what the build wrote and adds, while gate 1
  keeps judged code from running at build time, a check of every swap of compiled code and every
  registration that Lean makes from the syntax gate 1 allows, by any route, including routes no
  source rule names (a constant `f._unsafe_rec`) and those of a later toolchain, which land in an
  extension outside `Built.allowedExtensions` and fail closed. It cannot catch code that ran during
  the build, which can edit the environment before Lean writes the `.olean` (`eval_command` and
  `double_elaboration` give it 0 violations), so gate 1's closed lists and bans stay its only guard
  against that.
- **A judgment builds with core's pins.** The judging directory's `lakefile.toml` requires the
  packages that `core/lake-manifest.json` requires, at its revisions, and its manifest is core's
  (`Accept.judgeLake`), so no workspace's Lake files reach a judgment. `lake comparator` runs
  under one more `bwrap` that mounts `core/.lake/packages` read-only at the judging directory's
  `packages/`, with no network. A judged file may import every library module that core's build
  has built (gate 1 rejects one with no built `.olean`). A package checked out at another revision
  than core's pin fails gate 2 with no judgment, and a write into the packages fails (the `lib_*`
  cases). Before any judged code runs, the gate resolves the judging workspace once
  (`lake resolve-deps`), and every comparator run mounts read-only the two paths in `.lake/` from
  which Lake picks the packages: `package-overrides.json`, which lists no overrides, and `config/`,
  the packages' compiled configurations (`Accept.lakeState`, the `model_package_override` and
  `model_lake_config` cases). The accepted record hashes `core/lake-manifest.json`.

## 3. How to verify

### What runs where

This is the check matrix. Before pushing, run every row that your change can affect, from the
repository root. CI runs the rows whose lanes read what a PR changes, and every row on each push to
main and once a day (Lane selection, below), except those marked local only; `gate` fails unless all
of them pass; only the scorecard's numbers and an explained diff mismatch never fail it.

A local or agent build may use Lake's cache for speed. CI and the nightly run every Lake job with
`LAKE_NO_CACHE=1`, and `mitos-gate workflow no-cache` checks that (`Suite.WorkflowNoCache` runs it on the workflows in `lake test`), so a pass that depends on the cache is
never merge evidence. Confirm cache-sensitive results (trust, cheats, sandbox) in CI.

| Command | Checks | Run it on | A failure prints |
|---|---|---|---|
| `lake build` | the gate and the core spec compile | any Lean change | Lean's `error: <file>:<line>:<col>: …` lines, then `error: build failed` |
| `lake exe mitos-gate imports` | each Lean file under `core/`, `gate/` and `gate-test/` imports only its layer's roots; `--policy` prints the table (see Libraries) | any import change | `<file>:<line>:<col>: <message> [<rule>]` per violation, then `<n> import violation(s) in core/, gate/ and gate-test/` |
| `lake exe mitos-gate lock --check` | `statements.lock` matches the compiled spec, and the root and core `lake-manifest.json` list the same git packages | any change under `core/` or to a pin | `- <old line>` and `+ <new line>`, then `statements.lock is out of date: the meaning of the trusted core changed.`; `statements.lock header does not match MitosGate.Lock.header`; `<n> spec module(s) is/are not reached from Mitos.Core.Spec: import it/each from core/Mitos/Core/Spec.lean, which is a spec change` after a line `core/<module>.lean: Mitos.Core.Spec does not import <module>, directly or transitively, so statements.lock has no line for its declarations`; or `root and core manifests disagree: …` |
| `lake exe mitos-gate lock-models --workspace examples/acme --check` | `examples/acme/models.lock` pins every file under `Models/`; CI checks it at gate 0 | any change under `examples/acme/Models/` | `- ` and `+ ` lines, then `examples/acme/models.lock is out of date: it does not match the files under Models/.`; or `::error::lock-models stopped on an I/O error: …` (a model file that is not UTF-8) |
| `git diff --no-renames --name-only -z origin/main...HEAD \| .github/scripts/ci-trust.sh spec-paths` | whether the diff touches a spec path (section 2), which needs the owner's `spec-approved` label | every PR | `required` or `ordinary`. In CI, `gate` fails with `These spec files changed without the spec-approved label:` and the paths |
| `lake test`, or one suite with `lake test -- --suite <Name>` | the Lean suites in `gate-test/MitosGateTest/Suite/`: `Reachability` (every gate and test module is built, every suite registered, and no `gate/*-test.sh` runs `lake env lean`, `lean --run` or `lean --stdin` or `lake build`s a `MitosGate` module, because a Lean check is a suite here), `LintAllowlist` (gate 1's rules), `LintRatchet` (every ban and every rule of gate 2's built check has a cheat case or is in `eval/cheats/unguarded`), `BuiltCheck` (gate 2's built check: its rules on fixtures, and the sandboxed reader on probe modules it builds with `lean -o` in a scratch directory, with its fail-closed cases), `CiLogSanitize` (no printed line forges a workflow command or a `VERDICT:` line), `CiSelect` (the command that `ci-lane.sh select` and `project` run with `lean --run`: the NUL-separated path lists, the result file, no output on standard output, the usage exit code, and that the lane list of the fixtures is that of `ci-lane.sh --lanes`), `CheatsRunner`, `AcceptRecord`, `Driver`, `SuitesVerify`, `YamlViewProperty` (the YAML view on 4000 trees from a fixed seed), `Judgment` (how the gate judges the comparator's output), `OutcomeKernels` (`Outcome.kernels` names every kernel the pinned Lake's comparator runs), `ModelFiles` (gate 0's reading of model files), `LockMeaning` (which edits of the core move a line of `statements.lock`; it edits and rebuilds only fresh copies of the core in scratch directories, so no suite writes the repository's `core/`, its build or `statements.lock`; about 4 minutes) `ChildTimeout` (the bound on the suites' child processes), `LockHeader` (the lock's header check), `Imports` (`mitos-gate imports` on each layer's allowed and forbidden roots, and every pinned package is a root), `LandCloses` (which issues a pull request's body closes), `CheatsShard` (the cheat corpus's shards and their aggregate), `WatchCli` (the `watch` commands), `WatchAudit` (the Watch audit on planted violations), `WorkflowCli` (`mitos-gate workflow parse`, `leaves` and `placement` on the 148 fixtures of `gate/workflow-fixtures/cases.json`, the generated structure and line-work cases, a copy of `ci.yml` with one change each, the live workflows and the setup action, and 26 mutations of two workflows: the refusals and exit codes, no `PANIC`, and an accepted file's leaves rebuild into one tree), `WorkflowCacheKey` (`mitos-gate workflow cache-key`: the live workflows and the setup action are accepted, the 27 one-change copies of them that the retired `cache-key.test.sh` rejected are rejected with its diagnostic, and so is a copy for each rule that none of them reached; a rewrite of the writer that decodes to the same tree is accepted, a list that names `Land` beside another workflow is refused, a name written with an escape is read, and a flow-style trigger is refused; each call's exit code, empty standard output, exact standard error and no `PANIC`), `WorkflowNoCache` (`mitos-gate workflow no-cache`: the live workflows and `ci-lane.sh` are accepted, 41 one-change copies of them are rejected with the exact diagnostic, and the `env` precedence, the file-name rule, the list of Lake jobs and the exit-2 refusals; each call's exit code, empty standard output, exact standard error and no `PANIC`), `WorkflowSelect` (`mitos-gate workflow get` and `each`: every pick, subtrees, order, cardinality, the refused selector grammar, bad arguments and files, and a selected value or key that would forge a runner command; each call's exit code, exact standard output, empty standard error exactly on exit 0, and no `PANIC`), `WorkflowPins` (`mitos-gate workflow pins` on a copy of the live workflows with one change each: the live bundle's silence, the exact refusal and exit code of each change to the retired land workflow, the app-token mint, `ci.yml`'s triggers, schedule (the select step runs once, first and with its id; the build job's output, the lane condition and the lane matrix are exact) and environment, `nightly.yml`'s comparator and canary and `owner-ping.yml`, and each change that must stay accepted; and the setup action's cleanup step read through `workflow get` and `each`, run under `.github/scripts/cache-logs.test.sh` in its three scenarios, and refused for each of seven changes; each call's exit code, empty standard output, exact standard error and no `PANIC`), `SuitesVerifyGateTests` (`mitos-gate suites verify` refuses a bad `gate-tests` checkout, record or shard), `SandboxArgv` (`MitosGate.Sandbox`'s printed command, in process: the golden argument vectors of the worker and the author policy, the `--seconds` limits, the printer's refusals and exit codes, the scratch overlaps, the path syntax, and the file-system refusals of `authorPolicy` and `workerPolicy` on fixture directories; no `bwrap`) and `SandboxProbes` (the enforcement probes of P3-003: each attack, run by a Python payload under the author and the worker policy of `Sandbox.argv`, is stopped, and gets through when one mechanism is removed from the command; the probe builds of `lean` and the printer's missing-tool refusals; it needs a normal user, `bwrap` and unprivileged user namespaces, and fails without them; about 3 minutes) | any change under `gate/` or `gate-test/` | `mitos-test: <n> suites, <m> failed`, then `mitos-test: failed: <suite file>` for each; the suite's log above names the check |
| `lake --dir run test` | the Lean suites of `run/RunTest/Suite/`, which `run/RunTest.lean` lists: `Digest` (the SHA-256 that the record gives each suite file). With `--record-dir DIR` it writes the record that `prove` checks with `mitos-gate suites verify --prefix run-tests` | any change under `run/` | `FAIL <check>` lines, then `mitos-run-test: <n> suites, <m> failed` |
| `cd core && lake check` | the core has no `sorry` and uses only `propext`, `Quot.sound` and `Classical.choice` | any change under `core/` | Lake's `error:` lines |
| `cd core && lake comparator --paranoid` | the implementation proves exactly the Challenge, on every kernel | any change under `core/` | `Your solution is okay!` on success; otherwise the cause, such as `Illegal axiom detected: '<name>'` or `Challenge and solution theorem statement do not match` |
| `.github/scripts/accept-plugins.sh --lint-only`, then `--record` | gates 0–6 with `--paranoid` on every plugin in `examples/acme/Plugins/`, and each `examples/acme/accepted/*.json` is what the gate writes | a change to the gate, a plugin, a model or `core/` | `GATE <n> <name>: FAIL` and `VERDICT: REJECTED (gate <n>: <name>)`, or `::error::accept-plugins.sh: …` |
| `lake exe mitos-gate cheats [<case>…]` | every cheat case ends as its `expect` says (The cheat corpus) | a change under `gate/` or `eval/cheats/` | rows ending `<-- FAIL`, then `cheat corpus: FAILURES (logs in .lake/cheats/)` |
| `lake exe mitos-gate runlog --head ops/runs` | the run-log records (`ops/runs/README.md`); CI adds `--base` with the merge base's `ops/runs` | a new run record | `::error file=<f>,line=<n>::<message>` lines, then `<n> run-log problem(s); see ops/runs/README.md` |
| `lake --dir eval/score exe mitos-score <fixture-dir>`, for each directory in `eval/fixtures/` | precision and recall per edge type against the hand labels | a change to the resolver, a plugin, a fixture or the scorer | the numbers never fail; a scorer error exits non-zero |
| `lake --dir eval/diff build`, `eval/diff/check-pins.sh`, `eval/diff/selftest.sh`, `lake --dir eval/diff exe mitos-diff eval/diff` | the `GoMod` plugin against the vendored `go mod edit -json` outputs | a change to `GoMod` or `eval/diff/` | `mitos-diff` exit 1: a mismatch `eval/diff/triage.tsv` does not explain, or a stale line there (a warning on a PR); exit 2: unreadable input |
| `lake --dir eval/mutants exe mitos-mutants --prepare <dir>` | every case in `eval/mutants/cases/` prepares, the lint refuses exactly the `rejects=lint` cases, and a case with `breaks=` names every Challenge theorem | a change to the Challenge, the proofs or `eval/mutants/` | `<case>: <reason>`, or `<theorem>: no case with breaks= and no rejects= names this theorem` |
| `gate/<name>-test.sh` | the shell suite of one gate area, such as `gate/land-*-test.sh` for Land, for what tests code that is not Lean (a Go or Python oracle, a JavaScript action, a shell script) and, until its move PR lands, a suite of Lean code that needs Git, Lake packages or `bwrap`: a new test of Lean code goes in `lake test` even then (`plan/phase-3.md`, Tests); the gate-tests lanes run every `gate/*-test.sh` suite, sharded by `.github/scripts/gate-tests.py` (Lane selection says when CI runs them) | a change to the area the suite names | `FAIL` lines, or `<n> passed, <m> failed` |
| `python3 .agents/scripts/agents-skills.py check` | the neutral tree under `.agents/` matches its roster, and the root `AGENTS.md` stays a short pointer | any change under `.claude/skills/`, `.claude/agents/` or `.agents/`, or to `AGENTS.md` | `<kind>: <path>: <detail>` per fault; after a rewrite-class edit, run `stamp` first (`.claude/README.md`) |
| `.claude/scripts/plan-tasks.test.sh` | every plan row that links an issue has a task file with a Design block, or is in `.claude/scripts/plan-tasks.pending`, a list that only shrinks: a listed row with a valid file fails | a change to `plan/` or `tasks/` | `FAIL the tree`, then one line per offending row or file |
| `.claude/scripts/pre-pr-check.test.sh`, `.claude/scripts/gh-api-rest.test.sh`, `.claude/scripts/sourced-bash.test.sh` | `pre-pr-check.sh` on replayed past findings; `gh` called only as `gh api`, never GraphQL; sourced bash files have a shebang and pass `shellcheck -x` | a change to the script tested | `FAIL` lines, non-zero exit |
| `.claude/scripts/usage-sum.test.sh`, `.claude/scripts/open-pr.test.sh`, `.claude/scripts/watch-github.test.sh`, `.claude/hooks/*.test.sh` | the script or hook of the same name; local only | a change to the script tested | `FAIL` lines, non-zero exit |
| `.claude/scripts/pre-pr-check.sh [--task <file>] [--body-file <file>]` | advisory, on the committed head before the PR opens; local only | every PR | `pre-pr-check: <kind>: <detail>` per finding and exit 1, or `pre-pr-check: clean at <head> against <base>` |

The table is not the full list of the checks CI runs on a PR. `.github/workflows/ci.yml` and the
one script it runs, `.github/scripts/ci-lane.sh`, are: the script holds every command, and
`.github/scripts/ci-lane.test.sh` pins each job's and lane's steps. CI also runs the script tests
under `.github/scripts/` (`*.test.sh`, `gate-tests.test.py` and `ci-select-mutants.test.py`) and the
example workspace's build (`cd examples/acme && lake build`). The `build` job's first step chooses
the lanes (Lane selection, below). `prove` fails unless every job before it succeeded, the lane job
ran exactly when build selected a lane, the run-log records pass (`mitos-gate runlog`, run with the
gate binary that the build job linked) and the evidence of each lane family that build selected
verifies (`mitos-gate suites verify`, and `mitos-gate cheats aggregate` for the cheat corpus), and
`gate`, the only required check, reads `prove`.

A gate file that a module imports must itself be a module, because a module cannot import a
non-module file. The build-time audits that walk the environment (`gate/MitosGate/Watch.lean`,
`SuitesAudit.lean`, `Yaml.lean`, `Sandbox.lean`, `CheatsRun.lean`, `CheatsFixture.lean`,
`LandCloses/Fixtures.lean` and `LockCases.lean`), the lock fixtures `LockFixture.lean` and
`LockFixtureMeta.lean`, and the files that import them stay non-module on purpose: as modules,
the audits would see only what their imports export, and the fixtures keep the lock's cases on
non-module files.

`core/lakefile.toml`, `run/lakefile.toml`, `eval/mutants/lakefile.toml` and
`examples/acme/lakefile.toml` set `requiresModuleSystem = true`. All Lean files of `run/`, the
`Mutants` library and `Main.lean` of `eval/mutants/`, and the files of `examples/acme/` are
modules. The `Refute.lean` files under
`eval/mutants/cases/` are not: each is a case's own text, with plain imports and no module
word, and the runner writes it as a module. Every other Lean file the runner writes into a
workspace is a module too: the generated Challenges and solutions, and the probes it builds. So
none of these builds logs a warning. Lake warns at each non-module file that imports a core
module: in `eval/diff` and `eval/score`, which import core and acme modules. No package sets
`allowNonModules` to hide the warning, and the schema of `.github/scripts/run-boundary.sh` bars it, and any value of
`requiresModuleSystem` but `true`, from `run/lakefile.toml`. In a module, a `main` without
`public` is private, and the linker then takes another `main` from the toolchain's libraries,
which behaves as `lean4export` and exits 0. So after the build, the same script reads the
compiled C of each `lean_exe` root in `run/` and fails unless it defines `_lean_main`, and
`eval/mutants/Main.lean` ends with a `run_cmd` that fails its build unless it declares a public
`main`.
[Milestone 15](https://github.com/kitimark/mitos/milestone/15) tracks each other package until it
sets `requiresModuleSystem = true` too.

The nightly (`.github/workflows/nightly.yml`) adds the scorecard of every fixture with its diff
against main's numbers (`lake --dir eval/score exe mitos-score --all eval/fixtures [<baseline>]`),
the differential run against Go (`eval/diff/check-pins.sh --online`, then
`lake --dir eval/diff exe mitos-diff eval/diff --refresh`, which fails on an unexplained
mismatch), mutation testing on the external kernels (`lake --dir eval/mutants exe mitos-mutants
--paranoid`, where every Challenge theorem must be broken by a refuted case), and the toolchain
canary (`.github/scripts/bump-lean.sh <version>`, then the checks on the newest stable Lean and a
newer release candidate). It also dispatches `ci.yml` on main (the `ci-on-main` job, the shape of
`main-cache.yml`'s dispatch), so every lane runs once a day on the whole tree.

### Lane selection

A pull request runs the lanes that read what it changes. Main runs every lane, on each push and in
the nightly's daily dispatch.

**Selecting.** The first step of `build`, `ci-lane.sh select`, runs the base commit's
`gate/MitosGate/Workflow/CiSelect.lean` (the blob of `HEAD^1`) with `lean --run`, under the toolchain
that the base commit's `lean-toolchain` names, in a folder outside the checkout and before any code of
the pull request runs. A pull request that edits the table is so selected by the table it replaces.
Its input is `git diff-tree -r --no-renames --name-only -z HEAD^1 HEAD`, so a rename lists both
paths. It writes one JSON list of lane names to a file and prints nothing. Every lane runs when
the event is not a pull request, when the selector fails or prints a byte, when the file holds
anything but one list of known lane names, when no path changed, or when the base has no selector yet.
The list is the job output `lanes`, the matrix of the `lane` job, which is skipped when the list is
empty. `ci-lane.sh --lanes` is the one list of lane names; `CiSelect.ciLanes`, which the theorems
and fixtures use, is checked against it.

**Areas.** Each path is in one area, and a job reads some areas. The shared area, which every job
reads, holds every path that no row below names, every pin name (`lean-toolchain`, `lakefile.toml`,
`lakefile.lean`, `lake-manifest.json`, `.gitattributes`, `.gitignore`, `.gitmodules`) at any depth, and
every path with an empty, `.` or `..` segment. The Lean modules of `gate/` stay shared: every lane
runs one linked binary, and no projection can tell which of its modules a lane uses. The areas that
only some jobs read:

- no lane: `docs/`, `plan/`, `tasks/`, `reports/`, `research_notes/`, `.agents/`, `.cursor/`,
  `ops/runs/`, `.claude/` (but `.claude/scripts/lib/`, `land.sh` and `land-queue.py`, which lanes
  run, are shared), `README.md`, `CLAUDE.md` and `AGENTS.md`. No lane reads
  them. A PR that changes only these selects no lane, and `prove` and `gate` still run.
- eval work: `eval/diff/`, `eval/mutants/`, `eval/score/`, `eval/fixtures/` and `eval/oracle/`,
  below the folder (a file of one of those folders' lakefiles, manifests and toolchain pins is
  shared, and so is all of `eval/cheats/`). Only the `eval` lane reads them. A PR that changes only
  these selects `eval`.
- gate scripts: the `.sh`, `.py` and `.cjs` files directly below `gate/`, and everything below
  `gate/watch-fixtures/` and `gate/workflow-fixtures/`. The `core`, `gate-tests` and `lean-tests`
  lanes read them, and no other job. A PR that changes only these selects those lanes. Every other
  path of `gate/` is shared: the Lean modules, `Main.lean`, the lakefiles, `vendor/` and any folder
  that is added later.

**Projection.** On a pull request, the first step of `build` and of each lane, `ci-lane.sh
project <job>`, deletes from the working tree every tracked file of an area that the job does not
read, by the table of the merge commit it projects. A check that reads such a file by path fails in
the pull request that adds the read, whatever that pull request selects (#783, where a gate suite ran
a hook's test that no row named). The `rules`, `prove` and `gate` jobs delete nothing. Projection
does not stop a read through Git's objects (`git show HEAD:docs/x`), a restore of the deleted files
(`git checkout -- .`), or a walk or an existence test over a dropped area. A step of `rules`,
`ci-select.test.sh`, finds the first two in the code that lanes run, against an exact list of the
files that read Git objects, with their line counts and why each reads no dropped area; a new
reader, or one gone, fails until the list is edited, in a file the owner merges. The daily run covers
a walk.

**What pins the table.** `CiSelect.lean` imports only `Init`. Its theorems, and the `#guard`
fixtures, which include #783, #922 and #1002, are checked by `lake build`. `lean --run` runs
compiled code, which `#guard` and the theorems do not check, so `ci-select.test.sh` refuses in
the file every source of compiled code that differs from its kernel definition (`implemented_by`,
`extern`, `export`, `csimp`, `init`, `partial`, `unsafe`, `opaque`, `axiom`, `sorry`, `native`,
macros and syntax, attributes, imports and every `#` command but `#guard`), and
`ci-select-mutants.test.py` mutates that check, the Git-read check, `select`, `project` and `prove`.
A change to the table is a change under `gate/`, which is shared: every lane runs, and the owner
merges it.

### Lock files pin meaning

`statements.lock` pins every declaration in `Mitos.Core.*`: the SHA-256 of the canonical form of
its type, and of its value for a definition, read from the compiled environment
(`gate/MitosGate/Lock.lean`). Each `<workspace>/models.lock` pins the SHA-256 of every regular file
under its `Models/`. `core/Challenge/` and `core/comparator.json` state what the core
implementation must prove. All of them are spec paths: only a spec PR regenerates a lock, with
`lake exe mitos-gate lock` or `lake exe mitos-gate lock-models --workspace <workspace>`.
Definition values are locked, because a definition such as `Mitos.Anchored` is a statement of
meaning. Theorem proofs are not: re-proving is fine, changing what is proved is not. A model's
instances, classes and attributes can change what its statements and the gate's Challenge mean, as
an instance of `LT` changes `<`. Gate 1 allows them in models (#941), because they live in the
files `models.lock` pins, so changing one needs `spec-approved` like any other model edit. A
plugin may declare instances too (the owner, 8 Dec 2026): gate 3 compares each obligation with the
generated Challenge as a kernel term, so a plugin's instance cannot change what an obligation means.

### The acceptance gate

`lake exe mitos-gate accept --workspace <dir> --plugin <Name> --model <Models.X.model> [--paranoid]
[--record] [--skip-lint] [--lint-only]` runs gates 0–6 on one plugin and its model. Each gate
prints `GATE <n> <name>: PASS` or `FAIL`, and the last line is `VERDICT: ACCEPTED` or
`VERDICT: REJECTED (gate <n>: <name>)`.

| Gate | Rejects | Implemented by |
|---|---|---|
| 0 provenance | a toolchain pin that does not match; a plugin name that is not a plain identifier, or a model not of the form `Models.X.model`; a `models.lock` that does not list every file under `Models/` once with its hash; a symlink, a model file that is not UTF-8, or a `.lean` file under a `Corpus/` directory | `gate/MitosGate/Accept.lean` |
| 1 lint | in a plugin or a model: a token that `Lint.banned` lists (`sorry`, `axiom`, `partial`, `unsafe`, `implemented_by`, `extern`, `_unsafe_rec` (Lean compiles a definition `f` from a constant `f._unsafe_rec`, with no attribute), `native_decide` and more, and `noncomputable`, which a model may write: `Lint.modelAllowed`); a top-level command, also after `… in` and inside `mutual`, whose syntax kind the closed list `Lint.TopCommand.forPlugin` does not hold: a plugin may write only a module doc, `namespace`, `section`, `end`, `open`, declarations, `deriving instance … for`, `variable`, `universe`, `mutual`, `set_option`, `attribute`, `#check`, `#print`, Mathlib's `irreducible_def` and Mathlib's `sudo set_option`, and any other command, the toolchain's or a library's, is rejected, because a command can declare syntax, run code the file wrote or register it to run later (`#eval`, `run_cmd`, notation, macros, `initialize`, simprocs, `register_try?_tactic`, Mathlib's `register_hint` and the rest; #461); a library term or tactic that runs code the file wrote or closes a goal with `sorry`, by word (`Lint.libraryWords`, part of `Lint.banned`: `eval%`, `run_tacq`, `calc?` and more) or by syntax kind (`Lint.bannedKinds`: Mathlib's `trace e` on a term that is not a string literal and more); a toolchain or library form that expands to a banned form, by syntax kind (`Lint.aliasKinds`, part of `Lint.bannedKinds`: Lean's `∎` and `stop`, Mathlib's `dyadic_interval` and `dyadic_interval?`); an attribute outside the closed list `Lint.Attribute`, `simp`, `instance`, `ext` and `reducible`, `local` or not, whatever library declares it, because an attribute can run the declaration it tags, as `@[unused_variables_ignore_fn]` does in the file and in every file that imports it (an attribute that one of the file's word bans names, such as `implemented_by`, is reported by that word alone); `include_str`; a token that starts with `#` and does not begin a command, such as `#[` or Mathlib's `#check` tactic, since only the closed list of commands judges a `#` word; a name of an option that changes how Lean parses the file (`Lint.parserOptions`: `doc.verso…` and `internal.parseQuotWithCurrentStage`), whichever command sets it, while no ban reads the name of any other option that `set_option` sets; an import outside its row of `lake exe mitos-gate imports --policy`; a file that is not a `module`, a `prelude` header, or a `meta import` or `import all` (a plain or `public` import is allowed); a file where Lean's parser stops early. Lint parses each file with the syntax of the toolchain and of the library modules Lean loads for it as a module, its imports and their `public import`s (`MitosGate.Loaded`), and follows the scoped syntax that `open`, `namespace`, `section`, `end` and `… in` turn on, as Lean does. It rejects a file whose scopes it cannot follow: a scope command inside another command (`parse:scope`), more than 64 readings of an `open` that the file's own namespaces may shadow (`parse:open`), or an import of a library module with no built `.olean` (`parse:library`). A model may hold only a module doc, `namespace`, `section` with any header the other rules pass (`meta` is a banned word), `end`, `open`, `deriving instance … for`, `variable` with no modifier but `private`, `universe`, `set_option`, `mutual` blocks of declarations, and declarations (`instance`, `class`, `opaque` and `deriving` clauses included) whose modifiers are at most a doc comment, attributes, `private`, `protected`, `noncomputable` and `nonrec`, each also after `set_option … in` (`Lint.TopCommand.forModel`, part of the plugins' list, and `Lint.checkModel`). Each violation prints `<file>:<line>:<col>: <message> [<rule>]` | `gate/MitosGate/Lint.lean` |
| 2 sandbox build | a plugin that does not build inside bubblewrap, which can write only to the judging project's `.lake` but not to the paths there from which Lake picks the packages, reads core's built packages read-only and has no network; a judging workspace that does not resolve with core's pins, with no judgment; then, once the comparator passed, a built judged module (the plugin and each model file with a built `.olean`) whose compiled code can differ from its kernel-checked definitions: an `implemented_by` pair other than the `T.ctorIdx` ↦ `T.ctorIdx._impl` pair Lean writes (`built:implemented_by`), entries in an environment extension outside the closed list `Built.allowedExtensions`, such as `extern`, `export`, `csimp`, `init`, syntax, macros, linters and `register_hint` (`built:extension`), an `unsafe` constant that no such pair targets (`built:unsafe`), a constant `f._unsafe_rec` that is not the `partial` twin Lean writes for a safe `f` of the same module, or a `partial` constant that is no such twin (`built:unsafe_rec`), and compiled code under a name the module does not own, or under a name an imported module also compiles (`built:compiled_name`). One reader process per module (`mitos-gate built-scan`, under `Sandbox.reader`: read-only, no network, no writes) imports the built module and prints its facts, with a module's compiled names read from its `.olean` and from its `.ir` file (#964); each violation prints `  built:<rule> <module> <subject>: <detail>`, and a reader that fails, times out or prints past 64 MiB ends gate 2 with no judgment | `lake comparator`, `Accept.resolveJudgeLake`, `Accept.builtGate`, `gate/MitosGate/Built.lean` (the rules), `gate/MitosGate/BuiltScan.lean` (the reader) |
| 3 statements | theorems or an extractor definition that differ from the generated Challenge as kernel terms | `lake comparator` |
| 4 axioms | any axiom but `propext`, `Quot.sound` and `Classical.choice` | `lake comparator` |
| 5 kernels | with `--paranoid`, a proof that lean4lean, nanoda, con-leche, con-ron or the paranoid Lean kernel refuses | `lake comparator --paranoid` |
| 6 model adequacy | a model whose adequacy module does not prove `Mitos.Model.Adequate`, or a model layout outside the rules below; judged before the plugin is built | `gate/MitosGate/Accept.lean`, `lake comparator` |

The owner, 8 Dec 2026, dropped the gate 1 bans that gates 3–5 already cover: `opaque` and
`irreducible_def`, `instance` in plugins, the `set_option` allowlist (gate 5's kernels refuse a
proof that `debug.skipKernelTC` let in, and gate 4 the `sorry` that `debug.byAsSorry` makes), and
in models `variable`, `universe`, `mutual`, `private`, `protected` and `nonrec`. The cheat cases `option_skip_kernel_tc`, `option_by_as_sorry` and
`plugin_instance_restated` pin those gates. An option that changes how Lean parses the file stays
banned (`verso_doc_eval`): with `doc.verso` set, Lean elaborates the `lean` code blocks of a doc
comment as commands, and gate 1 reads a doc comment as text. Macros, notation, `#eval` and the
other commands outside gate 1's closed list, `include_str`, `noncomputable` in plugins, Aesop
attributes and the rest of the model lists stay banned until checks that judge them exist.
The owner, on #964 (9 Dec 2026, merging its design, #992), lifted `model:section`: a model is a
module, and its `@[expose] public section` is what makes its definitions part of the statements. A
`meta` section stays banned by word.

The Challenge for a plugin is generated by the gate from Mitos-owned obligations
(`Mitos.Anchored`, `Mitos.SoundWrt`, `Mitos.CompleteWrt`); the agent never writes it.
`Mitos.CompleteWrt` matches an emitted fact by kind and identity only, not by span or by how often
it occurs. `--model` names a `def` or an `abbrev`, not an `export` alias, which fails at gate 2
with `Unknown identifier`; no gate checks that yet (`tasks/gate3-qualified-challenge.md`).

Each plugin and model file is a `module` (#964). A model writes `@[expose] public section`
after its imports, so its definitions are public and their bodies reach the plugin's proofs; a
plugin writes `public section`, so its obligations are public names. Each import is a
`public import`. A declaration outside a public section, or marked `private`, gets a mangled
name: an obligation stated that way is missing, and gate 3 rejects the plugin
(`plugin_private_obligation`). `private` hides nothing from gates 3 to 6, which read each
module at the private level (`plugin_private_axiom`, `plugin_private_sorry`,
`module_adequacy_hidden_sorry`).

For `--model Models.X.model`, gate 6 judges three modules that `models.lock` pins:

- the model module `Models.X` declares `Models.X.model`. Gate 3's Challenge imports only this
  module, so the model must be declared within its reach;
- the examples module `Models.X.Examples` declares `Models.X.model.examples :
  Mitos.ModelExamples`: golden files, each with every fact the model must say holds in it and no
  other. It imports only `Mitos.Core` and the pinned libraries, so a golden fact shares no
  definition with the model. Write golden facts as literal values, field by field, taking each
  span from `Span.after`, as `examples/acme/Models/ToyRequire/Examples.lean` does;
- the adequacy module `Models.X.Adequacy` imports the other two, and no other model module imports
  the examples module. It proves `Models.X.model.adequate : Mitos.Model.Adequate Models.X.model
  Models.X.model.examples`: on each golden file a fact holds exactly when it is listed, every
  listed fact is anchored, and some golden file lists a fact whose kind and identity no fact of
  another golden file has.

With `--paranoid`, nanoda overflowed its stack on a `decide` that compared whole facts built from
a non-ASCII file. So the toy's adequacy module checks each literal golden fact with `simp` and
leaves `decide` only byte counts. No proof compares `String`s.

What gate 6 does not show:
- whether the golden files are the right ones, or enough of them;
- anything about the model on files that are not golden.

A model whose `Holds` is true exactly on its golden facts, a lookup table, is adequate, and a
lookup-table extractor that knows only the golden files passes every gate against it. Owner review
of `Holds` carries that, and later the corpus and differential runs of gate 7 will too. Gate 8 is
human review. Both come in later phases.

### The cheat corpus

Each `eval/cheats/<case>/` overlays the example workspace's plugin, model modules or corpus data,
and its `expect` file says how the gate must end:

```
full=1                      # the full gate must reject at this gate
comparator_only=reject@4    # with lint skipped, the later gates must still reject (or "accept")
why=Leaves the completeness proof as `sorry`.
```

`full` and `comparator_only` are required. `why=` states the attack in the present tense: what the
case does and what it would get accepted, with no history. A `comparator_only=accept` case is an
attack that only lint stops; it may name the rule it pins with `guards=<rule>`, the id in brackets
at the end of each gate 1 violation. A guard also holds on a case whose `--skip-lint` run gate 2's
built check alone rejects (`Cheats.pastComparator`), since `full=1` still fails the corpus when the
lint rule goes. `built=R1,R2` names the built check's rule ids (`built:extension` and the others of
`Built.Rule.all`) that the `--skip-lint` run must list: that run ends at gate 2, its built check
counts `n > 0` violations, lists `n` lines, and names exactly those ids, so the case pins each one
(`Cheats.builtHolds_iff`). `model_approved=yes` re-pins `models.lock` before gate 0, for
a model the owner approved. `heavy=yes` runs the case alone, because it needs much memory. Each
`lock_append=` line is appended to the case's `models.lock` (a case keeps no `models.lock` of its
own, since CI reads every `models.lock` path as spec). The parser is in
`gate/MitosGate/Cheats.lean`, and an unknown key or a key given twice is an error.

`lake exe mitos-gate cheats` runs every case twice, through the full gate and with `--skip-lint`,
each in a fresh copy of the workspace, `--jobs N` at a time (default 4), each stopped after
`--timeout S` seconds (default 600). Naming cases runs only those. The logs are
`.lake/cheats/<case>.full.log` and `<case>.comparator.log`, and CI uploads them as the `cheat-logs`
artifact when the run selected the cheat shards (a PR that selects none leaves no artifact).

### Security fixes

- **Input property first.** State what a fix protects as a property of the gate's inputs, such as
  "a model's meaning depends only on its locked bytes", before choosing how to enforce it.
  Enforce it by isolation, so that untrusted code cannot reach what the property rules out. A
  token ban adds defence in depth on top of isolation; it does not replace it.
- **A cheat case per check.** Each check that a fix adds or restores lands with a corpus case
  that the check rejects. With the check removed, the case's full run, or its `--skip-lint` run
  for a check after gate 1, no longer matches its `expect`: it is ACCEPTED, or rejected at another
  gate. So a rebase that drops the check turns the corpus red. The PR shows that flip with one run
  of the case on the gate without the check. A run that another check rejects at the same gate
  does not pin this one.
- **Test the premise.** A fix has failed when a later cheat or verifier gets past it. After two
  failed fixes that rest on one premise, write the premise down and test it directly before a
  third fix.

## 4. How to observe

### Run log

One JSON record per agent task attempt, in `ops/runs/<date>/<task>-<role>-<attempt>.json`, on one
line. `ops/runs/README.md` has the schema and the rules, and `lake exe mitos-gate runlog` checks
them. `outcome` is one of `in-review`, `merged`, `stuck`, `counterexample`, `abandoned`.

### Scorecard

PRs get the fixture scorecard as a comment from the `scorecard-comment` job in `ci.yml`: one card
for each directory in `eval/fixtures/`, scored against that directory's `labels.tsv`. The nightly
writes every fixture's numbers and their diff against `main`'s to the run summary and the
`scorecard` artifact, and it warns when a repo-level edge has more derivations than D1's threshold
(`plan/phase-2.md`, Scope decisions). The numbers never fail a run; a scorer error does.

### Owner catch-up on GitHub

The owner catches up on GitHub, not in chat. What needs the owner is assigned to them
(`is:open assignee:kitimark`) with a `## Catch-up:` comment, and the milestones hold what comes
next. Only the orchestrator writes the milestone descriptions and assigns the owner. An Implementor
reports its head and evidence in its PR body or a PR comment. The rules are in
`.claude/skills/kitimark-mode/references/root.md`, Catching the user up.

### Tripwires: stop and fix first

| Signal | Meaning | Action |
|---|---|---|
| Precision of `checked` edges below 1.0 | a model or a proven statement is wrong | stop other work; spec issue to the owner |
| A cheat passes the full gate | the gate is broken | stop accepting plugins until fixed |
| A mutation of our code still passes a theorem | that theorem is too weak | spec issue: strengthen it |
| Trusted code grows with no spec PR | scope creep in what must be trusted | block until justified |
| Agent lint hits spike | a task is too hard or a statement is wrong | review the task, not just the agent |
| Proof checking time grows week over week | proofs are getting slow | refactoring task |
| The next-toolchain canary fails | an upgrade is coming | schedule the bump early |

A toolchain bump also rechecks two facts about gate 1. Lint follows scoped syntax by
rebuilding each file's parser state from the modules Lean loads for a module with its imports
(`MitosGate.Loaded`, read from `Lean.importModulesCore`: an import below the root is followed
only when it is `public`; reread that function against `Loaded`), and `Suite.LintAllowlist` of
`lake test` rechecks that state against a fresh `.exported` import's, on pairs whose closure
crosses a private import. And `Lint.runsInTerm` lists the terms and tactics found so far
whose elaborators evaluate a user term or declaration, not a closed set: read the new toolchain's
elaborators against it by hand, and check that no attribute of `Lint.Attribute` evaluates the
declaration it tags and that no command of `Lint.TopCommand` runs code the file wrote (#461). A toolchain bump also rechecks `Lint.bannedKinds` against the new syntax, with any new
macro that expands to a banned form (`Lint.aliasKinds`), `Lint.parserOptions` against the
options the new parser reads, and that Lean's compiler still looks up a definition's replacement code
only under the name `f._unsafe_rec` (`Lean.Compiler.mkUnsafeRecName`, which
`Lean.Compiler.LCNF.getDeclInfo?` reads), which `Lint.banned` bans. It rechecks gate 2's built
check too: `Built.allowedExtensions` against the new toolchain's environment extensions (an
extension whose entries can change what compiled code runs, or that runs code the file wrote,
stays off the list), the reader's reads of `Lean.Compiler.implementedByAttr`, `Lean.IR.declMapExt`,
the module entries and a module's `.ir` entries (`BuiltScan.observe`: a module's `.olean` holds
the compiled code only of what it exports or marks `meta`, and its `.ir` holds the rest), that
`Lean.privateConstKindsExt` still records only a declaration's kind, and that Lean still writes a recursive definition's
twin as a `partial` `f._unsafe_rec` and the ctorIdx pair as `T.ctorIdx` ↦ `T.ctorIdx._impl`.
`Suite.BuiltCheck` of `lake test` reruns the reader on its probes, where the honest probes, plain and
module, must still give 0 violations and a module must still give its plain twin's compiled
names, and `accept` on acme's plugins must still pass. A
pin move rechecks `Lint.libraryWords` and `Lint.bannedKinds` the same way, against the libraries'
new syntax, that no library macro expands an attribute of `Lint.Attribute`, that no library syntax,
macro or elaborator takes a command kind of `Lint.TopCommand`, and `Lint.parserOptions` against the
libraries' parsers.

### Phase review (L4)

At the end of each phase the owner reviews the scorecard trend and the run logs: exit criteria
(met or not, by the numbers), cost per task, where bugs were found, then re-plans the next phase.

## 5. Local setup

```bash
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
sudo apt-get install -y bubblewrap
# Only where AppArmor restricts unprivileged user namespaces, as on Ubuntu 24.04:
sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0
# Run the gate as a normal user: gate 2's built check reads in `Sandbox.reader`, which refuses root.
lake build && lake exe mitos-gate imports && lake exe mitos-gate lock --check
lake test
lake exe mitos-gate accept --workspace examples/acme --plugin ToyRequire --model Models.ToyRequire.model --paranoid
lake exe mitos-gate cheats
```
