# How Mitos is built: checks and observation

> **People review statements. Machines check proofs. Metrics decide when a phase is done.**

This file holds rules only. It does not list suites, probes, fixtures, files or failure output.
A PR that adds or changes a check, suite, probe or fixture edits the source and its tests, not this
file.

## 1. How to work

### Ordinary changes

One implementer owns the issue through verification, on any host. Put the user outcome and
acceptance cases in the issue. In one linked PR give a runnable command, its observed result
and a failure case. Read revisions and elapsed time from the CI run's head SHA and job start
and finish times. No separate design PR, task file, manual run record or routine status post is
needed. A design goes in the issue or the PR body, and a contract that outlives the work goes next
to the code that implements it. This supersedes older plan and issue boilerplate about routine
artifacts. Review the committed diff and draft PR against the issue and run the relevant
local checks. Choose help for a concrete risk. No roster, model choice,
comment pass, watcher or coordinator handoff is required for ordinary work.

Fix failing checks and blocking findings on the same PR. For example, if a CLI regression
still fails on the third push, the implementer reproduces it and continues. A helper returns
the failing command and output to that same implementer. Outside agents follow the same rule
on their own branches (#514). If scope grows, name the blocker and separate unrelated work. File a
follow-up only for a concrete outstanding risk. Ask the owner for reserved decisions.
A third iteration needs no new assignment or paperwork. No round count waives a check or
forces a handoff.

### Trusted changes

Hand off changes to meaning or enforcement to the owner for merge; no separate approval step
is required by CI. Preserve independent model review and the separation of model writer and
sandboxed pilot author.

Independent model review means that another agent, one that did not write the model, reads it in
the same working session and reports what it finds. That agent may come from any host or provider,
such as Claude Code, Codex or Antigravity. A review from a separate session is not required. The
agent that wrote a model never counts as its reviewer.

For new statements:

- **Spec PR** (small, the owner reviews it): statements as `Prop` definitions in
  `Mitos.Core.Spec`, such as `Mitos.Spec.Sound : Resolver → Prop`, never theorems with `sorry`;
  adequacy theorems (`Mitos.Core.Spec.Adequacy`) that obviously wrong implementations fail, so a
  later edit that weakens a statement stops one of them proving; a constructor of
  `Mitos.Spec.Obligation` and its case in `Obligation.Holds` for each statement the implementation
  must prove. **The contract** (`gate/MitosGate/CoreContract.lean`) has one entry for each
  component. The entry `resolver` states the one theorem that all of them hold and the programs it
  is about. `mitos-gate core` generates a Challenge from each entry on every run, in
  `core/.lake/challenge/`, because the comparator needs `sorry` holes there, so no tracked file
  holds them. The mutant runner reads the obligations from that theorem, and a case's `breaks=`
  names constructors. The JSON codec has a set of its own: `Mitos.JsonText.Obligation`, the entry
  `json` and the cases of `eval/mutants/cases-json/`. A spec that declares
  another `Obligation` under `Mitos.Core` needs an entry in `named` there, or a line in `pending` with
  the open issue that will add it. `mitos-gate core` fails without one.
- **Impl PR** (large, machine-checked): `Mitos.Impl.*` and `Mitos.Proofs.*`, outside the spec
  namespace, so it changes no spec file. `lake exe mitos-gate core` checks that the proofs state
  exactly what the contract states.

Spec paths are `core/Mitos/Core.lean`, `core/Mitos/Core/`,
`gate/MitosGate/CoreContract.lean`, `examples/acme/Models/` and the pins (see Libraries).
Keeping spec changes out of an impl PR is a review rule.

### Roles

The implementer works within the issue's scope and may edit their branch and PR. Leave labels,
owner assignments and milestones to the authorized roles. Never push to another agent's branch.
A verifier checks a head they did not write. Answer every review thread.

Use GitHub's native squash merge by default for a current PR with `gate` and every other required
check green at its head. Agents may squash-merge ordinary implementation PRs, pinned to the
checked head. Only the owner may post `/land`. Only the trusted Land workflow may enable
auto-merge on the owner's behalf, and only for a standalone PR. After any catch-up to `main`,
GitHub may squash-merge that PR once its required checks pass, including on a later head while
auto-merge is active. A stacked PR keeps the existing head-pinned flow. See [Land](land.md)
for cancellation and recovery. For ordinary work no verdict, PASS, reviewer of a given model or
effort, or claim of which model wrote the code is required. Agents hand off PRs touching the paths
the owner keeps (`.claude/skills/kitimark-mode/SKILL.md`, What stays with the user). `main` is protected: changes arrive by pull request with `gate` green, and
`.github/CODEOWNERS` shows the owner each PR on a trusted path. Required CI and normal GitHub
merge permissions are sufficient. The required `gate` checks that `prove` succeeded in the
same run. Label changes do not start CI.

### Rules for builders

- **Budget.** Respect explicit budgets, including pilot limits. When one runs out, the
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
packages of the root `lake-manifest.json`, and every layer of the import table takes all of them
(`gate/MitosGate/Imports.lean`, `lake exe mitos-gate imports --policy`). Prefer a library's
definition or lemma to a new one.

Libraries are for correctness of shipped code first and proof length second (the owner, 11 Dec 2026).
Where a module in `gate/`, `eval/`, `run/` or `examples/*/Models` decides something (a verdict, a
plan, a schedule, a partition, a merge, a parse), the decision is a pure Lean function with a
theorem that states its behaviour, proved against a library's model where one fits: `List` and
`Multiset` lemmas for order and partition, `List.Pairwise` and `Relation` for chains and
uniqueness, CSLib `LTS` and simulation for traces and refinement, `Std.Do` (`mvcgen`) for monadic
code, Plausible for a property not yet proved, Aesop for routine closure. The IO driver around it
stays thin: argv, files, processes and exit codes, covered by tests. A new or changed decision
function without a theorem or property test blocks its PR unless identified as IO glue.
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

This is the check matrix. Before pushing, run every row that your change can affect, from the
repository root. CI runs the rows whose lanes read what a PR changes, and every row on each push to
main and once a day (Lane selection, below), except those marked local only; `gate` fails unless all
of them pass; only the scorecard's numbers and an explained diff mismatch never fail it.

A local or agent build may use Lake's cache for speed. CI and the nightly run every Lake job with
`LAKE_NO_CACHE=1`, and `mitos-gate workflow no-cache` checks that, so a pass that depends on the
cache is never merge evidence. Confirm cache-sensitive results (trust, cheats, sandbox) in CI.

Every `lake build` in `.github/` that compiles passes `--wfail`, so a warning fails it, one of
Lake's own included, such as a missing `module` header: the CI lanes, the nightly and its canary,
the benchmark, the acceptance trial and `mutants-warn.sh`. `ci-lane.test.sh` refuses one without
the flag. Lake has no lakefile key for this, so pass the flag by hand, as in `lake build --wfail`.
`lake comparator` takes no such flag. For core's generated Challenge, `core/lakefile.toml` turns off
the warning about its `sorry` holes and makes every other Lean warning in it an error, in the canary
too.

| Command | Checks | Run it on |
|---|---|---|
| `lake build` | the gate and the core spec compile | any Lean change |
| `lake exe mitos-gate imports` | checks import roots under `core/`, `gate/`, `gate-test/` and `tools/`. See `--policy` for the table | any import change |
| `lake exe mitos-gate manifests` | `Mitos.Core.Spec` reaches every spec module in this checkout's `core/`; the root, `examples/acme`, `eval/score` and `eval/mutants` `lake-manifest.json` list core's git packages at the same URL, revision and `subDir`, and take `mitos-core`, `mitos` and `acme` from this checkout's own folders; `eval/diff`'s lists no package. `run/` has its own check, `mitos-gate run-boundary` | any change under `core/`, to a pin or to a `lake-manifest.json` |
| `lake test`, or one suite with `lake test -- --suite <Name>` | the Lean suites in `gate-test/MitosGateTest/Suite/` and `tools/BenchTest/Suite/`. Each file declares one `@[mitos_suite]` and receives its own log and record row | changes under `gate/`, `gate-test/` or `tools/` |
| `lake --dir run test` | the Lean suites that `run/RunTest.lean` lists, one of which runs the compiled JSON codec on JSONTestSuite (`run/RunTest/Json/`) | any change under `run/`, or to the JSON codec |
| `cd core && lake check` | the core has no `sorry` and uses only `propext`, `Quot.sound` and `Classical.choice` | any change under `core/` |
| `lake exe mitos-gate core --paranoid` | the resolver and the JSON codec each prove exactly what `gate/MitosGate/CoreContract.lean` states, on every kernel, and every `Obligation` of the spec has a contract or is on the pending list. It generates the Challenge, so a bare `lake comparator` in `core/` has nothing to compare | any change under `core/`, or to the contract |
| `lake exe mitos-gate accept --all --lint-only`, then `--judge` | gates 0–7 with `--paranoid` on every plugin in `examples/acme/Plugins/` | a change to the gate, a plugin, a model or `core/` |
| `lake exe mitos-gate cheats [<case>…]` | every cheat case ends as its `expect` says (The cheat corpus) | a change under `gate/` or `eval/cheats/` |
| `lake --dir eval/score exe mitos-score <fixture-dir>`, for each directory in `eval/fixtures/` | precision and recall per edge type against the hand labels; the numbers never fail | a change to the resolver, a plugin, a fixture or the scorer |
| `lake --dir eval/diff build`, `lake --dir eval/diff exe mitos-diff pins eval/diff examples/acme/Models/GoMod/Corpus`, `lake --dir eval/diff test`, with the Go of `eval/diff/.go-version` on `PATH` | `eval/diff/pins.tsv` and `licences.tsv` against the GoMod corpus's `go.mod` files and licence texts, and `mitos-diff --refresh`, which writes the GoMod corpus's `expected.tsv` from `go mod edit -json`; gate 7 compares the corpus with the plugin | a change to `eval/diff/` or to the GoMod corpus |
| `lake --dir eval/mutants exe mitos-mutants --prepare <dir>` | every case in `eval/mutants/cases/` prepares as it says, and a case claims to break each constructor of `Mitos.Spec.Obligation`; with `--contract json --cases-dir eval/mutants/cases-json`, the same for the JSON codec and `Mitos.JsonText.Obligation` | a change to the contract, the proofs or `eval/mutants/` |
| `lake --dir eval/mutants test`, or one suite with `lake --dir eval/mutants test -- --suite <Name>` | the Lean suites in `eval/mutants/MutantsTest/Suite/`, on the driver of `lake test` and with its options: both runs of the `--prepare` row above; `mitos-mutants` reuses core's packages: with a scratch git package added to a copy of core, a run gives the checkout's verdict, changes no package file and fetches nothing, and with the package deleted it exits 2 before any run; the generator is deterministic, shards its candidates and refuses what it must. The copy of core starts with a copy of the checkout's built packages, so build core first | a change to `eval/mutants/` or to core's packages |
| `eval/oracle/test.sh`, with the Go of `eval/diff/.go-version` on `PATH`, after `lake build L4YAML.Parser.Composition` | the Go and Lean oracles of `eval/oracle/`: their `go vet` and `go test`, `refresh.sh` writes a corpus's `expected.tsv` and its `--check` reports drift without writing, `refresh.sh` refuses another Go and an L4YAML that is not built from its sources, and every mutant that `mutants.py` plants is caught. The eval lane runs it | a change to `eval/oracle/` |
| `t=$(mktemp -d) && RUNNER_TEMP="$t" GITHUB_RUN_ID=1 lake test -- --native --record-dir "$t/gate-tests-0"` | The `gate-tests-0` lane runs Land and workflow-tree. Each program has its own process, log and record row. The `prove` job checks each child with `suites verify --native`. A new test of Lean code goes in `lake test` even when it runs Git or Lake (`plan/phase-3.md`, Tests) | a change to one of those areas |
| `python3 .agents/scripts/agents-skills.py check` | the neutral tree under `.agents/` matches its roster, and the root `AGENTS.md` stays a short pointer | any change under `.claude/skills/`, `.claude/agents/` or `.agents/`, or to `AGENTS.md` |
| `python3 .agents/scripts/pilot-usage.test.py` | totals, missing counters and invalid rows, local only | changes to the pilot usage helper |
| `.claude/scripts/*.test.sh`, `.claude/hooks/*.test.sh` | the script or hook of the same name; one that `.github/scripts/ci-lane.sh` does not run is local only | a change to the script tested |

The table is not the full list of what CI runs: `.github/scripts/ci-lane.sh`, the one script
`.github/workflows/ci.yml` runs, holds every command, including the script tests under
`.github/scripts/`. `prove` fails unless every job before it succeeded and the evidence of each
lane that `build` selected verifies; `gate`, the only required check, reads `prove`. The nightly
(`.github/workflows/nightly.yml`) adds the scorecard trend; the differential run, which refreshes
each model corpus with its oracle (but `ProtoRpc` and `ToyRequire`, `eval/oracle/README.md`) and fails
on any change, checks the go.mod pins online, runs
`mitos scan` on the 13 pinned repositories with the 20 designated pairs and re-reads every span
with `run/check-evidence.sh`; mutation testing on the external kernels and the toolchain canary;
and runs every lane on main.

Every Lean package is on the module system (`requiresModuleSystem = true`), and none sets
`allowNonModules` to hide Lake's warning (`Suite.ModuleSystem`). An executable root that is a module
declares a public `main`, because a private one links another `main` from the toolchain that exits 0.

### Lane selection

A pull request runs the lanes that read what it changes; main runs every lane, on each push and
once a day. The table of areas and lanes is `gate/MitosGate/Workflow/CiSelect.lean`, with its
theorems and fixtures, and `.github/scripts/ci-lane.sh` runs it.

- **The base selects.** The base commit's table selects, before any code of the pull request
  runs, so a pull request cannot pick its own lanes. Selection fails closed: when the selector
  fails or its result is not a list of known lanes, every lane runs.
- **Prove checks the selected lanes.** Before unpacking the gate, the shell checks the job
  results independently. The built gate's `workflow evidence plan` then requires unique names
  from the selector inventory, complete shard groups, and the Lean and runner tests together.
  Only an explicit empty list permits a skipped matrix. The adapter records each family after
  its verifier succeeds. `workflow evidence confirm` checks that list against the same job
  results and selection. A bad selection at this stage fails the run.
- **Shared paths.** The Lean modules of `gate/` are read by every lane but `kernel`: every such lane
  runs one linked binary, and no projection can tell which of its modules a lane uses. A pull
  request that changes only paths no lane reads (docs, plans, tasks, agent rules) selects no lane;
  `gate` still runs.
- **The kernel lane.** `kernel` runs `cd core && lake check` alone, the sandboxed kernel replay of
  core. It reads only the shared area: `core/`, the toolchain and every pin, `.github/` and every
  path no row names. A pull request that changes only the gate, its tests, the example workspace,
  the tools, the runner or the cheat corpus skips it. Its projection deletes those files, so it
  does not check the handed-over gate tree. `core` still builds core and runs
  `mitos-gate core --paranoid` on every pull request that selects it.
- **Runner inputs.** When selected, `run-tests-0` starts on a fresh hosted runner without a
  checkout. Build packs the tracked paths in `.github/scripts/runner-inputs.sh` and the commit
  and tree IDs. Setup extracts the gate binary and core dependencies from this run's build.
  The suite can use Git in its temporary fixture repositories. The job checks that an omitted
  file cannot be read or restored from the checkout. In its own checkout, `prove` verifies the
  run, revision, suite inventory, source hashes and results. This separates local inputs. It
  does not prevent network access or replace the plugin sandbox.
- **Projection.** Other matrix lanes delete tracked files outside their areas on pull requests.
  Git objects remain available there, so `.github/scripts/ci-select.test.sh` still checks Git
  readers except the three runner fixture readers. The daily run covers every lane. The `rules`,
  `prove` and `gate` jobs delete nothing.
- **A change to the table** is a change under `gate/`: every lane runs, and the owner merges it.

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
SHA-256 of the plugin, every file under `Models/`, the core files a plugin reaches, core's manifest
and the toolchain. A scan takes it at the start, writes it in the graph, uses it in the result cache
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
| 0 provenance | a toolchain pin that does not match; a malformed plugin or model name; a symlink, a model file that is not UTF-8, or a `.lean` file under a `Corpus/` directory | `gate/MitosGate/Accept.lean` |
| 1 lint | in a plugin or a model: what could run code the file wrote, close a goal with `sorry`, declare syntax or change how Lean parses the file, in the toolchain's or a library's spelling; a command or an attribute off its closed list; an import outside its row of the import table; a file that is not a `module`, or whose scopes and syntax lint cannot follow as Lean does | `gate/MitosGate/Lint.lean` |
| 2 sandbox build | a plugin that does not build in the sandbox, with no network and core's packages read-only; a judging workspace that does not resolve with core's pins; then, once the comparator passed, a built judged module whose compiled code can differ from its kernel-checked definitions | `lake comparator`, `gate/MitosGate/Accept.lean`, `gate/MitosGate/Built.lean`, `gate/MitosGate/BuiltScan.lean` |
| 3 statements | theorems or an extractor definition that differ from the generated Challenge as kernel terms | `lake comparator` |
| 4 axioms | any axiom but `propext`, `Quot.sound` and `Classical.choice` | `lake comparator` |
| 5 kernels | with `--paranoid`, a proof that an independent kernel or the paranoid Lean kernel refuses | `lake comparator` with the kernels of `paranoidKernels` (`gate/MitosGate/Accept.lean`) |
| 6 model adequacy | a model whose adequacy module does not prove `Mitos.Model.Adequate`, or a model layout outside the rules below; judged before the plugin is built | `gate/MitosGate/Accept.lean`, `lake comparator` |
| 7 corpus | in the model's corpus (`Models/<M>/Corpus/`): a malformed table, a file outside its layout, or a pinned case it does not hold; a plugin whose worker does not build from the judged build; a case whose path the model's `classify` does not read; a path of `paths.tsv` whose class differs from the model's; a case on which the plugin's compiled code does not end well within its time; a mark with a field whose span does not read in the case's bytes; a case whose set of observations, each a type with its named fields and their texts, differs from `expected.tsv` after the triage lines, or a triage line that is not used. A worker that the sandbox refuses to start, or a case it refuses to run, is no judgment | `mitos-gate accept`, which runs the plugin as `mitos-gate extract` does |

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
values, field by field, with each span from `Span.after`, and check them without a `decide` that
compares `String`s: under `--paranoid` it overflowed nanoda's stack
(`examples/acme/Models/ToyRequire/`).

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
skipped must end, so a check after gate 1 stays pinned even where lint also stops the case. Each
case gets two runs: `--lint-only`, which stops after gate 1, and `--skip-lint`. The full gate's
result is the lint run's when that rejects, and the other run's when lint passes, so no gate after
lint runs twice (`CheatsRun.full_gateSteps`). The keys and their parser are in
`gate/MitosGate/Cheats.lean`; an unknown key or a key given twice is an error. `why=` states the
attack in the present tense: what the case does and what it would get accepted, with no history.
`lake exe mitos-gate cheats` makes both runs of every case, each in a fresh copy of the workspace.
CI uploads the `cheat-logs` artifact when the run selected the cheat shards.

For three shards, `CheatsRun.shardOrder` puts five rows of measured cases first. Each column
goes to one worker by index modulo three. Keep the remaining names in alphabetical order.
With other shard counts the entire list stays alphabetical.

To recalibrate, compare both runs of each case in `timing.tsv` across several successful runs. Count
a second of exclusive work as four worker-seconds at `--jobs 4`. Check the slowest shard and the
time through `gate`, including queue delays. The hints are compiled into the gate. Neither the
worker nor the verifier reads prior timings. Both derive the partition from the live directory.
Inspect it with `lake exe mitos-gate cheats --list --shard 0/3` and residues 1 and 2.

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

### Pilot attempts

Any model provider can run a Phase 3 pilot. In the attempt's PR (or issue if there is no PR),
give the convention, attempt number, provider and model when known, wall time, number of
`accept` runs, each failed gate or stop without a verdict, and outcome. Link this evidence
from [the pilot report](https://github.com/kitimark/mitos/issues/677). No separate run record
is required. All authors follow the same independence, sandbox, budget and acceptance rules.

Report **output tokens + cached input tokens read** for the author's calls during the attempt.
Include retries once each. Exclude setup, coordination, uncached input and cache writes. Use
the provider's final usage counters, a scoped usage export or a journal. Give the source and
the two components when available. Count a cumulative total once, never alongside its deltas.
Tokenizers and caching policies differ, so these counts do not establish relative cost.

If either counter is missing for any call, report the available component and mark the combined
count **unavailable** with a reason. A measured zero is valid. Never estimate a missing value
or substitute all input tokens. Missing telemetry alone does not disqualify an attempt.
Keep historical totals with their original sources. Publish aggregates only, never raw journals,
request IDs or private links.

For example, a provider reporting 40 output and 12 cached input tokens gives 52. A provider
reporting only 40 output gives `output 40, cache-read unavailable, total unavailable`.
For a local sum, pipe one JSON object per completed call to the optional helper. Map the
provider's counters to these names, using `null` for an unknown value. A `null` result means
unavailable. Supply each call once. An attempt-wide summary can be reported directly.

```sh
printf '%s\n' '{"output_tokens":40,"cache_read_tokens":12}' | python3 .agents/scripts/pilot-usage.py
```

For example, an API may label these fields `completion_tokens` and
`prompt_tokens_details.cached_tokens` or `output_tokens` and
`input_tokens_details.cached_tokens`. Use the corresponding fields for the API version
that served the call. Do not add a reasoning subtotal already included in output.
For compatible Claude journals, `.claude/scripts/usage-sum.sh --tokens <journal>` handles
repeated content blocks and fallback iterations. Neither helper needs to run inside the
author sandbox.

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
