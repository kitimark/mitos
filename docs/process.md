# How Mitos is built: checks and observation

> **People review statements. Machines check proofs. Metrics decide when a phase is done.**

This file holds rules only. It does not list suites, probes, fixtures, files or failure output.
A PR that adds or changes a check, suite, probe or fixture edits the source and its tests, not this
file.

## 1. How to work

### Try first, harden later

Mitos is an experimental project. Make the change, get it merged once `gate` is green, and fix what
breaks. Add a guard only after the problem it catches has happened (the owner, 24 and 25 December 2026).
The theorem or test that a new decision needs is no such guard (kitimark-mode, Lean first).

- **No trial period.** Nothing waits for a number of runs, nightlies or days before it is used. The PR
  says how to turn the change off, and what would show that it is wrong.
- **One review at most.** Ordinary work needs none. Where a second look helps, one agent reads the
  change once, and the implementer fixes what blocks and tests the fix, with no second read.
- **Short evidence.** The PR body gives a command, its result, a failure case and what was not tried. It
  needs no threat model, no sweep of planted faults and no replay of old runs.
- **The first real run may come after the merge.** What runs only on `main`, such as a new workflow, lands
  untried and the PR says so. The implementer checks its first run, then opens a fix or a revert.
- **Settle small choices yourself.** Take the option that is easier to undo, name it in the PR and go on.
  A design needs no approval before you build it. Ask the owner only about what kitimark-mode, What
  stays with the user, keeps, what can't be undone, or a change to what they asked for.

This section does not cover what decides whether a plugin, a model or a proof is accepted: anything that
the first three points under What blocks name (kitimark-mode, Rounds), what CI may skip of it, and what Land
merges. Trusted changes, Security fixes and Rounds cover that. Who merges stays as it is.

### Experiments

An experiment is a branch that tries an idea and never merges. Put `try-` in its name, as in
`claude/try-shared-lexer`. It needs no issue, PR, design, threat model, theorem, test, review or yes
from the owner. One agent may write a model and its plugin together.

On that branch, change anything the idea needs: a gate, a statement, a limit, a check. Use `sorry`,
and leave checks red. Push the branch, so that the work outlasts the session. With no PR it starts
no CI.

Nothing on it counts as accepted, and it is not evidence that a plugin, a model or a proof is right.
When you stop, tell whoever asked what you tried, what a run showed, and what is still unproved or
switched off. "It does not work, because" is a good result.

To keep a result, start a new branch from `main`, bring over what you need and follow the rules
below. Whoever wrote a model in an experiment is still its writer, so another agent reviews it.

These hold on every branch: `CLAUDE.md`, Attribution; no key, token or ID; no push to a
branch that another agent works on; Fable only when the owner asks; and what stays with the user
outside the repo (kitimark-mode).

### Ordinary changes

One implementer owns the change through verification, on any host. Work that one PR finishes needs no
issue: its PR body says what the user gets, and stands in where a rule names the issue. Otherwise put
the user outcome and acceptance cases in the issue. In one PR give a runnable command, its observed
result and a failure case. Read revisions and elapsed time from the CI run's head SHA and job start
and finish times. No separate design PR, task file, manual run record or routine status post is
needed. A design goes in the issue or the PR body, and a contract that outlives the work goes next
to the code that implements it. This supersedes older plan and issue boilerplate about routine
artifacts. Review the committed diff and draft PR against the issue and run the relevant
local checks. Choose help for a concrete risk. No roster, model choice,
comment pass, watcher or coordinator handoff is required for ordinary work.

Fix failing checks and blocking findings on the same PR. For example, if a CLI regression
still fails on the third push, the implementer reproduces it and continues. A helper returns
the failing command and output to that same implementer. Every agent follows the same rules,
from any provider (#514). If scope grows, name the blocker and separate unrelated work. File a
follow-up only for a concrete outstanding risk. Ask the owner for reserved decisions.
A third iteration needs no new assignment or paperwork. No round count waives a check or
forces a handoff.

### Trusted changes

Hand off changes to meaning or enforcement to the owner for merge; no separate approval step
is required by CI. Preserve independent model review. The agent that wrote a model may also write its
plugin.

Independent model review means that another agent, one that did not write the model, reads it in
the same working session and reports what it finds. That agent may come from any host or provider,
such as Claude Code, Codex or Antigravity. A review from a separate session is not required. The
agent that wrote a model never counts as its reviewer.

Do not wait for the owner in between:

- **A design needs no approval first.** Build a statement, a model or a gate check on your own picks. The
  PR body lists each pick and what the other choice would change, and the owner decides at the merge.
- **Stack what comes next.** A plugin or a proof may start before its model or statement has merged, in a
  PR on top of it (kitimark-mode, Stacks). The owner lands both, or the plugin or proof merges once the
  model or statement is on `main`. An agent never merges it while a PR that the owner keeps is open below.
- **To loosen acceptance, open a PR that does nothing else.** It says what could be accepted
  afterwards that is refused today, whether that has happened, and what the check costs. The owner
  decides by landing it.

For new statements:

- **Spec PR** (small, the owner reviews it): statements as `Prop` definitions in
  `Mitos.Core.Spec`, such as `Mitos.Rules.Sound : Resolver → Prop`, never theorems with `sorry`;
  adequacy theorems (`Mitos.Core.Spec.Rules.Examples`) that obviously wrong implementations fail, so a
  later edit that weakens a statement stops one of them proving; a constructor of
  `Mitos.Rules.Obligation` and its case in `Obligation.Holds` for each statement the implementation
  must prove. **The contract** (`gate/MitosGate/CoreContract.lean`) has one entry for each
  component. The entry `rules` states the one theorem that all of them hold and the programs it
  is about. `mitos-gate core` generates a Challenge from each entry on every run, in
  `core/.lake/challenge/`, because the comparator needs `sorry` holes there, so no tracked file
  holds them. The mutant runner reads the obligations from that theorem, and a case's `breaks=`
  names constructors. The JSON codec has a set of its own: `Mitos.JsonText.Obligation`, the entry
  `json` and the cases of `eval/mutants/cases-json/`. So has the codec of query responses:
  `Mitos.Query.Obligation`, `response` and `eval/mutants/cases-response/`, the reader and writer
  of snapshots: `Mitos.Snapshot.Obligation`, `snapshot` and `eval/mutants/cases-snapshot/`, the function
  that answers a request: `Mitos.Respond.Obligation`, `query` and `eval/mutants/cases-query/`, and the
  programs behind `mitos impact` and `mitos path`: `Mitos.Modules.Obligation`, `modules` and
  `eval/mutants/cases-modules/`. A spec that declares another `Obligation` under `Mitos.Core` needs
  an entry in `named` there, or a line in `pending` with the open issue that will add it.
  `mitos-gate core` fails without one.
- **Impl PR** (large, machine-checked): `Mitos.Impl.*` and `Mitos.Proofs.*`, outside the spec
  namespace, so it needs to change no spec file. `lake exe mitos-gate core` checks that the proofs state
  exactly what the contract states.

Spec paths are the ones kitimark-mode lists (`.claude/skills/kitimark-mode/SKILL.md`, What stays with
the user) and the pins (see Libraries). A small spec change may share a PR with its proof when the body
names each statement that changed. One that lets something more be accepted, or a large one, gets a PR
of its own.

### Roles

The implementer works within the issue's scope and may edit their branch and PR. Set the labels
and the milestone that fit, but not `landing:queue`, `landing:now` or `conflict`, which Land keeps.
Push to another agent's branch only after you take over its PR (kitimark-mode, Taking over a PR).
A verifier checks a head they did not write. Answer every review thread.

Use GitHub's native squash merge by default for a current PR with `gate` and every other required
check green at its head. Agents may squash-merge ordinary implementation PRs, pinned to the
checked head. Only the owner may post `/land`. Only the trusted Land workflow may enable
auto-merge on the owner's behalf, and only for a standalone PR. After any catch-up to `main`,
GitHub may squash-merge that PR once its required checks pass. A later push to any PR that a
`/land` covers ends that command, and the new head needs a new `/land`. See [Land](land.md)
for cancellation and recovery. For ordinary work no verdict, PASS, reviewer of a given model or
effort, or claim of which model wrote the code is required. Agents hand off PRs touching the paths
the owner keeps (`.claude/skills/kitimark-mode/SKILL.md`, What stays with the user). `main` is protected: changes arrive by pull request with `gate` green.
Required CI and normal GitHub merge permissions are sufficient. The required `gate` checks that `prove` succeeded in the
same run. Label changes do not start CI.

### Rules for builders

- **Budget.** Respect explicit budgets. When one runs out, the
  agent writes a stuck report (goal state, what it tried, best hypothesis) and stops. A `sorry`
  never reaches `main`.
- **Escalation ladder.** Hint (a lemma or an approach) → automation (`grind`, `decide`, hammer)
  → stronger model → pair with a person → split the task → revisit the statement.
- **Counterexample.** If the agent finds a counterexample to a statement or a model (checked with
  `decide` or Plausible), that is a success. It fixes the statement or the model in that one's
  open PR when the PR is its own, and otherwise in a new PR directly below its own, and goes on from
  there. The fix holds the counterexample as an example or a golden file and changes only what it shows
  wrong, never something else that a proof or a plugin would find easier. Another agent reads it.

### Libraries

Any pinned proved library may be used anywhere in Mitos's Lean source, with all its definitions,
lemmas, tactics, notation and attributes. The owner, 8 Dec 2026: "i'd like to treat we can use
any library likes Mathlib, CSLib, Batteries and any related libs into everywhere of this mitos
source code. i'd not to strict them likes this." The pinned libraries are `Init`, `Std` and the
packages of the root `lake-manifest.json`, and every layer of the import table takes all of them
(`gate/MitosGate/Imports.lean`, `lake exe mitos-gate imports --policy`). Prefer a library's
definition or lemma to a new one.

Libraries are for correctness of shipped code first and proof length second (the owner, 11 Dec 2026).
Where a module in `core/`, `gate/`, `run/`, `eval/mutants/` or `examples/*/Models` decides something
(a verdict, a plan, a schedule, a partition, a merge, a parse), the decision is a pure Lean function with a
theorem that states its behaviour, proved against a library's model where one fits: `List` and
`Multiset` lemmas for order and partition, `List.Pairwise` and `Relation` for chains and
uniqueness, CSLib `LTS` and simulation for traces and refinement, `Std.WP` (`vcgen`, under
`set_option experimental.vcgen true`) for monadic code, Plausible for a property not yet proved,
Aesop for routine closure. The IO driver around it
stays thin: argv, files, processes and exit codes, covered by tests. A new or changed decision
function there without a theorem or property test blocks its PR unless identified as IO glue.
Keep the decision and its coverage clear. Prefer existing lemmas from Lean,
Mathlib, CSLib and Batteries. Search where useful and flag obvious reinventions in review.
Explain a non-obvious proof or tradeoff when it helps the reader. No search diary is required.

A library's tactics run while a file elaborates. The kernel, axiom and comparator checks
apply to the proofs they produce as to any other. The core permits only
`MitosGate.permittedAxioms`, so a lemma that needs `native_decide` fails there.

- **A new pin is a manifest change that the owner merges.** A PR that adds a `[[require]]` to
  `core/lakefile.toml`, or moves `lean-toolchain`, `core/lakefile.toml` or a `lake-manifest.json`,
  goes to the owner for merge and rechecks gates 1 and 2 (Tripwires). Library revisions are set once, in
  `core/lakefile.toml`. Vendored code (`gate/vendor/` and its `MANIFEST`) is owner-merged too, and
  a new vendor needs its own provenance check: `.github/scripts/vendor-provenance.sh` checks
  L4YAML's only. L4YAML's `PIN` names the upstream commit's own toolchain, which may be older than
  mitos's (#1329): the provenance check compares the bytes with that commit, and
  `lake test -- --suite Vendor` runs `mitos-gate vendor check`, builds the vendored modules with
  mitos's toolchain and exercises the offline mutations. The independent, Lean-free rules job
  checks the local files against the manifest and pins the manifest's SHA-256 because its mock
  upstream starts from those files. For a vendor update, review the imports and startup forms,
  update `MitosGate.Vendor.reviewed` where needed and copy the reviewed result of
  `sha256sum gate/vendor/l4yaml/MANIFEST` into `.github/scripts/vendor-provenance.test.sh`.
- **Judged plugins and models** may use the libraries under gate 1's bans and closed lists (The
  acceptance gate). A judgment builds with core's pins: the judging directory requires core's
  packages at core's revisions, read-only, so no workspace's Lake files reach it
  (`gate/MitosGate/Accept.lean`). Gate 7 gives each worker build a private writable view of
  each package's `.lake/build/ir`. Cheat jobs use temporary copy-on-write overlays when a
  Bubblewrap mount probe succeeds. All other builds use temporary copies. Both paths discard
  the writes after the build (`gate/MitosGate/Corpus.lean`).

## 2. How to verify

### What runs where

Before pushing, run the checks that are fast and directly about your change: build what you edited,
then run its own suites and the cases you added or changed. Leave the slow and the wide ones to CI,
which runs every check whose lane reads what a PR changes, and every check on each push to main and
once a day (Lane selection, below). When CI is red, reproduce the check that failed with its row
here. `gate` fails unless all of them pass; only the scorecard's numbers and an explained diff
mismatch never fail it.

A local or agent build may use Lake's cache for speed. CI and the nightly run every Lake job with
`LAKE_NO_CACHE=1`, and `mitos-gate workflow no-cache` checks that, so a pass that depends on the
cache is never merge evidence. Confirm cache-sensitive results (trust, cheats, sandbox) in CI.

A warning fails CI. Lake has no lakefile key for this, so pass the flag by hand in a local build, as
in `lake build --wfail`.

| Command | Checks | A change to |
|---|---|---|
| `lake build` | the gate and the core spec compile | any Lean file |
| `lake test`, or one suite with `lake test -- --suite <Name>` | the suites in `gate-test/MitosGateTest/Suite/` and `tools/`; a new one needs a row in `gate/MitosGate/Workflow/Units.lean` | `gate/`, `gate-test/`, `tools/` |
| `lake --dir run test` | the suites in `run/RunTest/` | `run/`, the JSON codec, the query or snapshot contract |
| `lake exe mitos-gate imports` | each layer imports only what its row allows (`--policy` prints the table) | an import |
| `lake exe mitos-gate manifests` | every workspace holds core's pins, and `Mitos.Core.Spec` reaches every spec module | `core/`, a pin, a `lake-manifest.json` |
| `cd core && lake check` | no `sorry`, and only `propext`, `Quot.sound` and `Classical.choice` | `core/` |
| `lake exe mitos-gate core --paranoid` | the core proves what `gate/MitosGate/CoreContract.lean` states, on every kernel. It generates the Challenge, so a bare `lake comparator` has nothing to compare | `core/`, the contract |
| `lake exe mitos-gate accept --all --lint-only`, then `--judge` | gates 0–7 with `--paranoid` on every plugin; The acceptance gate has the command for one | the gate, a plugin, a model, `core/` |
| `lake exe mitos-gate cheats [<case>…]` | each cheat case ends as its `expect` says | `gate/`, `eval/cheats/` |
| `lake --dir eval/score exe mitos-score <fixture-dir>` | precision and recall on one of `eval/fixtures/`; the numbers never fail | the resolver, a plugin, a fixture, the scorer |
| `lake --dir eval/mutants test`, or one suite with `-- --suite <Name>` | every mutant case prepares as it says, and the runner's own tests. Build core first | `eval/mutants/`, a contract, core's packages |
| `lake --dir eval/diff test`, with the Go of `eval/diff/.go-version` on `PATH`, after `eval/oracle/trace/fetch-pins.sh "$PWD/eval/oracle/testdata/upstream/GoMod"` | the GoMod corpus and fixture against `go mod edit -json` | `eval/diff/`, the GoMod corpus or its fixture |
| `eval/oracle/test.sh`, with the same Go, after `lake build L4YAML.Parser.Composition` | the oracles of `eval/oracle/` | `eval/oracle/` |
| `t=$(mktemp -d) && RUNNER_TEMP="$t" GITHUB_RUN_ID=1 lake test -- --native --record-dir "$t/gate-tests-0"` | Land's tests and workflow-tree | Land, the workflow reader |
| `python3 .agents/scripts/agents-skills.py check` | the skill copies under `.agents/` equal their sources, and the root `AGENTS.md` stays a short pointer | `.claude/skills/`, `.agents/`, `AGENTS.md` |
| `.github/scripts/agent-tests.sh` | the tests of the agent hooks and scripts | `.claude/`, `.agents/scripts/` |

The table is not the full list of what CI runs: `.github/scripts/ci-lane.sh`, the one script
`.github/workflows/ci.yml` runs, holds every command, including the script tests under
`.github/scripts/`. `prove` fails unless every job before it succeeded and the evidence of each
lane that `build` selected verifies, but for the units that the run skipped (Skipped units, below); `gate`, the only required check, reads `prove`. The nightly
(`.github/workflows/nightly.yml`) adds the scorecard trend; the differential run, which refreshes
each model corpus with its oracle (but `ProtoRpc` and `ToyRequire`, `eval/oracle/README.md`) and fails
on any change, checks the go.mod pins online, runs
`mitos scan` on the 13 pinned repositories, checks the 20 designated pairs with `scan-report`, scans
again with `mitos verify --rescan` and re-reads every span with `run/check-evidence.sh`; mutation testing on the external kernels;
and runs every lane on main, and ends red when that run does. Its `full` job starts with no built tree.
The toolchain canary (`.github/workflows/canary.yml`) tries the next Lean once a day, so its failure
does not turn the nightly red. After each merge and each nightly, `.github/workflows/unit-ledger.yml` records
which CI units passed on `main`, and starts `ci.yml` when a unit has no pass (`plan/ci-cache.md`, Receipts). Pull requests skip units on it (Skipped units, below).

An executable root declares a public `main`, because a private one links another `main` from the
toolchain that exits 0.

### Lane selection

A pull request runs the lanes that read what it changes; main runs every lane, on each push and
once a day. The table of areas and lanes is `gate/MitosGate/Workflow/CiSelect.lean`, with its
theorems and fixtures, and `.github/scripts/ci-lane.sh` runs it.

- **What selects a lane.** That file and `.github/scripts/ci-select.test.sh` hold and explain the
  rules: the base commit's table selects, a failed selection runs every lane, and `prove` checks
  what was selected (`gate/MitosGate/Workflow/Evidence.lean`). A pull request that changes only
  paths no lane reads (docs, plans, tasks, agent rules) selects no lane; `gate` still runs.
- **No finer rows for the gate.** Every lane runs one linked gate binary, and no projection can tell which of
  its modules a lane uses. So do not add a row for one module. `kernel` uses the binary only to make its
  view, and a pull request that changes only `gate/` skips that lane. If the change breaks the view of
  `kernel`, the first red run is on `main`.
- **What projection misses.** On a pull request a lane deletes the tracked files it does not read,
  so a new read of one fails. A read through Git's objects fails in a unit's view (below). In lane code
  outside a view it still succeeds, and no check on the pull request looks for one.
- **Views.** Every lane but `run-tests-0` lists what each CI unit declares (`mitos-gate units plan`)
  and runs each unit with only those files, and none of the checkout's Git objects
  (`gate/MitosGate/UnitView.lean`). Four suites ask about every tracked file and run in the whole
  checkout (`always` in `gate/MitosGate/Workflow/Units.lean`).
  When a suite does not find a tracked file in CI, declare the file in the suite's row of
  `gate/MitosGate/Workflow/Units.lean`. To run the same way here, first run
  `.lake/build/bin/mitos-gate units plan`. To stop, remove `.lake/units`. A view separates local inputs.
  It does not prevent network access or reads outside the checkout.
- **What the runner lane does not isolate.** `run-tests-0` has no checkout, only the files that
  `.github/scripts/runner-inputs.sh` packs. That separates local inputs. It does not prevent
  network access or replace the plugin sandbox.
- **A change to the table** is a change under `gate/`: every lane but `kernel` runs, and the owner
  merges it.
- **Skipped units.** On a pull request a CI unit does not run when `main` has a receipt for it. A unit is a suite of
  `lake test`, the judging of a plugin, a cheat case, a mutant suite, a scorecard fixture, or as one each the `run/` suites, the
  kernel replay, the core contract, the oracles, the `run/` boundary and the native gate tests. A receipt is a pass of the last 7 days with the same key, so nothing that
  it depends on changed (`plan/ci-cache.md`). Every plugin is still linted, and each
  cheat shard runs at least one case. The merged `cheat-logs` hold only the cases that ran, and `prove` lists the
  others. The
  job `units-report` chooses them with the base commit's script and gate, and lists them in its summary. The
  lanes wait for it. When it fails, that is a warning and every unit runs. `prove` requires that every lane succeeded
  and, for the units whose runs are recorded, a pass or a skip by name of each. It fails when a suite has no row in the table of units. Runs on `main` and the
  nightly skip nothing. To run every unit on a pull request, change a file that all units depend on, such as
  `ci-lane.sh`, or run them here. If a skip hid a failure, the nightly shows it.

### Review keeps meaning

No lock or acceptance record is in Git. The files made parallel branches conflict, and the owner
removed them for the experimental phase. So no CI check reports that the meaning of
`Mitos.Core.*` or of a model changed: the diff of the spec paths does, and the owner merges those.
A library or toolchain bump can change what a statement means without changing a spec file, and
its review has to look for that. `gate/MitosGate/CoreContract.lean` states what the core
implementation must prove, and `mitos-gate core` still checks that.

A model's instances, classes and attributes can change what its statements and the gate's Challenge
mean, as an instance of `LT` changes `<`. Gate 1 allows them in models (#941), and changing one goes
to the owner for merge like any other model edit. A plugin may declare instances too (the owner,
8 Dec 2026): gate 3 compares each obligation with the generated Challenge as a kernel term, so a
plugin's instance cannot change what an obligation means.

`lake exe mitos-gate extract digest --workspace <dir>` prints each plugin's inputs digest: a
SHA-256 of the plugin, each module that it reaches in `Plugins/`, every file under `Models/`, the core files a plugin reaches, core's manifest
and the toolchain. A scan takes it at the start, writes it in the snapshot, uses it in the result cache
key, and stops when a file changes before the scan ends. The digest names inputs. It does not show
that the plugin passed gates 2 to 7: only the `accept` lanes on the same commit do.

### The acceptance gate

`lake exe mitos-gate accept --workspace <dir> --plugin <Name> --model <Models.X.model>` runs gates
0–7 on one plugin, its model and the model's corpus, and its last line is the verdict; `--paranoid`
adds the independent kernels: the toolchain's nanoda, con-leche, con-ron and paranoid Lean kernel,
which the gate names as the comparator's `external_kernels`. It leaves out lean4lean, which rejects
valid exports with `unknown constant 'Char.ofNat'` (#1343).

| Gate | Rejects | Implemented by |
|---|---|---|
| 0 provenance | a toolchain pin that does not match; a malformed plugin or model name; a plugin that imports a module of its folder or of `Plugins/Shared/` which is not a regular UTF-8 file; in `Models/`, a symlink, a file that is not UTF-8, or a `.lean` file under a `Corpus/` directory | `gate/MitosGate/Accept.lean` |
| 1 lint | in a file of the plugin or a model: what could run code the file wrote, close a goal with `sorry`, declare syntax or change how Lean parses the file, in the toolchain's or a library's spelling; a command or an attribute off its closed list; an import outside its row of the import table; a file that is not a `module`, or whose scopes and syntax lint cannot follow as Lean does | `gate/MitosGate/Lint.lean` |
| 2 sandbox build | a plugin that does not build in the sandbox, with no network and core's packages read-only; a judging workspace that does not resolve with core's pins; then, once the comparator passed, a built judged module whose compiled code can differ from its kernel-checked definitions | `lake comparator`, `gate/MitosGate/Accept.lean`, `gate/MitosGate/Built.lean`, `gate/MitosGate/BuiltScan.lean` |
| 3 statements | theorems or an extractor definition that differ from the generated Challenge as kernel terms | `lake comparator` |
| 4 axioms | any axiom but `propext`, `Quot.sound` and `Classical.choice` | `lake comparator` |
| 5 kernels | with `--paranoid`, a proof that an independent kernel or the paranoid Lean kernel refuses | `lake comparator` with the kernels of `paranoidKernels` (`gate/MitosGate/Accept.lean`) |
| 6 model adequacy | a model whose adequacy module does not prove `Mitos.Model.Adequate`, or a model layout outside the rules below; judged before the plugin is built | `gate/MitosGate/Accept.lean`, `lake comparator` |
| 7 corpus | in the model's corpus (`Models/<M>/Corpus/`): a malformed table, a file outside its layout, or a pinned case it does not hold; a plugin whose worker does not build from the judged build; a case whose path the model's `classify` does not read; a path of `paths.tsv` whose class differs from the model's; a case on which the plugin's compiled code does not end well within its time; a mark with a field whose span does not read in the case's bytes; a case whose set of observations, each a type with its named fields and their texts, differs from `expected.tsv` after the triage lines, or a triage line that is not used. A worker that the sandbox refuses to start, or a case it refuses to run, is no judgment | `mitos-gate accept`, which runs the plugin as `mitos-gate extract` does |

A plugin is `Plugins/<P>.lean` and every module that it reaches in its folder `Plugins/<P>/` and in
`Plugins/Shared/` (`gate/MitosGate/PluginModules.lean`). Gate 1 lints each of these files, and gate
2's built check and the inputs digest cover them all. A plugin's files may import `Plugins.<P>` and
`Plugins.Shared` modules, never another plugin's, and a shared module may import only shared ones.
So no plugin is named `Shared`. `accept --all` refuses a module that no plugin imports, because a
build of the workspace would compile it with no lint.

Gate 2's built check catches compiled code that differs from the kernel-checked definitions by
any route, but not code that ran during the build, so gate 1's closed lists and bans stay the only
guard against that.

The owner, 8 Dec 2026, dropped the gate 1 bans that gates 3–5 already cover: `opaque` and
`irreducible_def`, `instance` in plugins, the `set_option` allowlist (gate 5's kernels refuse a
proof that `debug.skipKernelTC` let in, and gate 4 the `sorry` that `debug.byAsSorry` makes), and
in models `variable`, `universe`, `mutual`, `private`, `protected` and `nonrec`. Cheat cases pin
those gates. An option that changes how Lean parses the file stays banned: with `doc.verso` set,
Lean elaborates the `lean` code blocks of a doc comment as commands, and gate 1 reads a doc comment
as text. Macros, notation, `#eval` and the other commands outside gate 1's closed list,
`include_str`, `noncomputable` in plugins, Aesop attributes and the rest of the model lists stay
banned until checks that judge them exist. The owner, on #964 (9 Dec 2026, merging its
design, #992), lifted `model:section`: a model is a module, and its `@[expose] public section` is
what makes its definitions part of the statements. A `meta` section stays banned by word.

The Challenge for a plugin is generated by the gate from Mitos-owned obligations
(`Mitos.Anchored`, `Mitos.SoundWrt`, `Mitos.CompleteWrt`); the agent never writes it.
`Mitos.Anchored` asks that each observation has a type and a shape that the model declares, that
every field reads its text in the file, and that the observations come in file order, each once.
`Mitos.CompleteWrt` asks for every observation that holds, with its own spans, so a second read of
one key counts (`eval/cheats/missed_occurrence/`). `--model` names a `def` or an `abbrev` declared with the type `Mitos.Model`. Gate 6
refuses a constant of any other type, even one with a coercion to `Mitos.Model`
(`eval/cheats/model_type_coercion/`), and gate 1 refuses the `export` command that an alias needs.

Each plugin and model file is a `module` (#964), and each import is a `public import`. A model
writes `@[expose] public section` after its imports, so its definitions and their bodies reach the
plugin's proofs; a plugin writes `public section`, so its obligations are public names. An
obligation stated outside a public section, or marked `private`, is missing, and gate 3 rejects the
plugin. `private` hides nothing from gates 3 to 6, which read each module at the private level.

For `--model Models.X.model`, gate 6 judges three modules. `Models.X`
declares the model, within reach of gate 3's Challenge, which imports only it. `Models.X.Examples`
declares `Models.X.model.examples : Mitos.ModelExamples`, golden files with every observation that
holds in each and no other. Each golden fact also states by hand the identity and the scope that its
type must give it, and whether it is a gap. The module imports only `Mitos.Core` and the pinned
libraries, so a golden fact shares no definition with the model. `Models.X.Adequacy`, the only model module that imports the
examples, proves `Models.X.model.adequate : Mitos.Model.Adequate Models.X.model
Models.X.model.examples` (`core/Mitos/Core/ModelExamples.lean`). Write golden facts as literal
values, field by field, with each span from `Span.after`, and check them with one `decide +kernel` for
each golden file (`exact_of_computed` in `examples/acme/Models/GoldenExact.lean`).

A model declares its observations in `types`: for each type its name, scope and site, and for each
shape its field names and how the key is made from them. `Adequate` asks that the types are
consistent (`TypesOk`), that every observation the model states has a declared shape, that the
golden files show each declared shape, and that they hold two occurrences wherever fields must be
grouped.

What gate 6 does not show:
- whether the golden files are the right ones, or enough of them;
- anything about the model on files that are not golden, except that each observation it states
  there has a type and a shape that its `types` declares, and that no two of one type start their
  site at the same byte;
- whether a field means what its name says. The owner's review of `types` and of the golden files
  carries that.

A model whose `Holds` is true exactly on its golden facts, a lookup table, is adequate, and a
lookup-table extractor that knows only the golden files passes gates 0 to 6 against it. Gate 7
rejects the pair on any corpus case that is not a golden file and holds an observation the real tool
reports.
A model written to fit the public corpus still passes gate 7, and the owner's review of `Holds`
carries that case. Gate 8 names the Phase 3 human review of the model and corpus; it is not a CI label check.

### The cheat corpus

Each `eval/cheats/<case>/` is an attack: it overlays the example workspace's plugin, model modules
or corpus data, and its `expect` file says how the full gate must end and how the run with lint
skipped must end, so a check after gate 1 stays pinned even where lint also stops the case. The
keys and their parser are in `gate/MitosGate/Cheats.lean`. `why=` states the attack in the present
tense: what the case does and what it would get accepted, with no history.

`threeShardPrefix` in `gate/MitosGate/CheatsRun.lean` balances the three CI shards. To recalibrate
it, compare both runs of each case in `timing.tsv` across several successful runs. Count a second
of exclusive work as four worker-seconds at `--jobs 4`. Check the slowest shard and the time
through `gate`, including queue delays. Inspect the result with
`lake exe mitos-gate cheats --list --shard 0/3` and residues 1 and 2.

### Security fixes

- **Input property first.** State what a fix protects as a property of the gate's inputs, such as
  "a model's meaning depends only on its locked bytes", before choosing how to enforce it.
  Enforce it by isolation, so that untrusted code cannot reach what the property rules out. A
  token ban adds defence in depth on top of isolation; it does not replace it.
- **A cheat case per check.** Each check that a fix adds or restores lands with a corpus case
  that the check rejects. With the check removed, the case's full result, or its `--skip-lint` run
  for a check after gate 1, no longer matches its `expect`: it is ACCEPTED, or rejected at another
  gate. So a rebase that drops the check turns the corpus red. The PR shows that flip with one run
  of the case on the gate without the check. A run that another check rejects at the same gate
  does not pin this one.
- **Test the premise.** A fix has failed when a later cheat or verifier gets past it. After two
  failed fixes that rest on one premise, write the premise down and test it directly before a
  third fix.

## 3. How to observe

### Tripwires: stop and fix first

| Signal | Meaning | Action |
|---|---|---|
| Precision of `checked` edges below 1.0 | a model or a proven statement is wrong | stop other work; fix it as in Counterexample and tell the owner |
| A cheat passes the full gate | the gate is broken | stop accepting plugins until fixed |
| A mutation of our code still passes a theorem | that theorem is too weak | spec issue: strengthen it |
| The next-toolchain canary fails | an upgrade is coming | schedule the bump early |
| The nightly scorecard shows a repo-level edge with more than 8 derivations | one edge record per derivation (D1, option C, the owner on [#156](https://github.com/kitimark/mitos/issues/156#issuecomment-6795388085)) may not scale | the owner reopens D1: option A (one chosen derivation per pair) if the counts explode, option B (ATMS labels) if users need minimal environments |

A toolchain bump or a pin move rechecks by hand what gates 1 and 2 assume about Lean and the
libraries, since some of their lists hold the cases found so far, not a closed set: the bans and
closed lists of `gate/MitosGate/Lint.lean` (`runsInTerm`, `libraryWords`, `bannedKinds` with
`aliasKinds`, `parserOptions`, `Attribute`, `TopCommand`) against the new syntax, elaborators,
macros, attributes and options; `MitosGate.Loaded` against `Lean.importModulesCore`; and, for
`gate/MitosGate/Built.lean` and `BuiltScan.lean`, `Built.allowedExtensions` against the new
environment extensions, the compiler's lookup of `f._unsafe_rec`, the `partial` twins and
`ctorIdx` pairs Lean writes, and what a module's `.olean` and `.ir` hold. `lake test` and `accept`
on acme's plugins must still pass.

## 4. Local setup

```bash
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
sudo apt-get install -y bubblewrap
# Only where AppArmor restricts unprivileged user namespaces, as on Ubuntu 24.04:
sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0
# Run the gate as a normal user: gate 2's built check starts its reader through `Sandbox.spawn`, which refuses root.
lake build && lake exe mitos-gate imports && lake exe mitos-gate manifests
lake test
lake exe mitos-gate accept --workspace examples/acme --plugin ToyRequire --model Models.ToyRequire.model --paranoid
lake exe mitos-gate cheats
```
