# CI verdict cache, per Lean module

**Status.** Design, 24 December 2026. It replaces the first design, which cached whole CI checks. Stage
1 (the nightly and the L4YAML pin) is built in #1514, the keys with their proofs in #1517, and the table of
units with a report on each PR in #1518, views, which give each unit only its declared files, in #1520, and the
closed list of symbols, initializers, unsafe code and axioms in #1519. `main` writes the ledger of the units
that passed (#1521), and a pull request skips every unit that has a receipt, the `lake test` suites since #1522 and the other kinds
since #1523. Nothing else below is built. The owner asked for this version on 24 December 2026: small units linked by their dependencies, as golangci-lint does it.

**Goal.** A pull request re-checks a unit only when the unit, or something it depends on, changed. A
theorem says that the result equals a full run. The nightly uses no cache.

## Answer

Yes, for most of the test time. The rule is the one golangci-lint uses:

| | golangci-lint | Here |
|---|---|---|
| Unit | a Go package | a test suite, cheat case, plugin, scorecard fixture or whole check |
| Follows | Go imports | Lean imports |
| Key | hash of own files and the keys of all imports, transitively (`HashModeNeedAllDeps`) | one hash of the unit and of everything it reaches |
| Salt: a change re-checks all | linter binary, settings, `go.mod`, Go environment | toolchain, pins, `ci.yml`, `ci-lane.sh`, setup |
| Stored | the package's issues | only "this key passed" |

Source: [`cache.go`](https://github.com/golangci/golangci-lint/blob/main/internal/cache/cache.go),
[`runners_cache.go`](https://github.com/golangci/golangci-lint/blob/main/pkg/goanalysis/runners_cache.go) and
[`run.go`](https://github.com/golangci/golangci-lint/blob/main/pkg/commands/run.go).

There is one real difference. A linter looks at one package and nothing else. Most checks here also run
a program built from this repository, such as the gate, and read files. So a unit depends on three
things: its module's imports, the gate commands it runs, and the files it reads.

Lake already works this way for compiling. This design does the same for checking.

## What it would save

A replay of the last 200 merges to `main`, with each merge's real import graph. Test work is the sum of
the units' own times; all 279 units take 78 minutes.

| | Test work, median | Test work, mean | Runner time, mean | Longest lane, median |
|---|---|---|---|---|
| Today | 72 min | 63 min | 30.8 min | 323 s |
| First design, whole checks | 54 min | 41 min | 18.8 min | 231 s |
| Per module, gate binary as one input | 51 min | 36 min | 17.8 min | 231 s |
| **Per module, following each gate command** | **16 min** | **29 min** | **15.0 min** | **231 s** |

- **The gain is in work, more than in waiting.** Runner time halves, but the longest lane falls only
  28%, because one slow unit still sets it. `Extract` alone takes 191 s. Splitting it, `Packages` and
  `SandboxProbes` brings the median to 196 s, against 280 s for today's rule with the same split.
- **Half of all merges rerun at most 10% of the units.** 9% rerun none, and 20% rerun almost all.
- **Following each gate command matters most.** If the gate binary counts as one input, any gate change
  reruns everything that uses it, and most of the gain is lost.
- **A few files cost the most:** `ci-lane.sh`, `Accept.lean`, `gate/Main.lean` and the root
  `lakefile.toml`. Splitting them later raises the hit rate with no change to this design.

These are estimates. Unit times are medians of 10 green PR runs of 23 and 24 December for suites, and one
run for cheat cases. Some are assumed: 85 s for a plugin (one run, five at once), 150 s for the runner
suites together, and equal shares for mutant cases. I listed by hand which files each suite reads. The
model leaves out queueing, `build` (63 s), `rules` and `prove`. It counts a unit as rerun when its key
differs from the parent commit's.

**Update, 24 December 2026: the last row needs one more change.** For the table of #1518 I traced which
files each suite and one case of each other kind open in a run. Judging a plugin or a cheat case opens
every model and all of `core/Mitos/`, not only its own model, which is what the replay above assumed. The
same replay with the table gives:

| | Test work, median | Test work, mean |
|---|---|---|
| The files that CI opens today | 46 min | 34 min |
| The same, but judging sees only its own model and the core files it imports | 16 min | 29 min |

So most of the gain at the median comes with #1520, which gives each unit only its own files. Units with
no fixed inputs, such as the suites that read every tracked file, are not in these numbers.

## Design

### One graph

Every node has a name, a text and a list of what it depends on:

- **Lean module:** depends on the modules its header imports. Mathlib and other packages are in the salt.
- **Data file:** depends on nothing.
- **Gate command,** such as `extract`: depends on its root module and `gate/Main.lean`.
- **Unit:** depends on its module or case folder, the test driver, the commands it runs, the files it
  reads, and the salt.

The key of a unit is the SHA-256 of its name and of every node it reaches: each one's name, file mode,
text and dependency names. `CodeAudit.closure`, the search that the gate's audits already use, finds
those nodes. A missing file gives no key, and a unit with no key runs. An import cycle gets a key like
anything else, but never a receipt, because no unit with one passes.

### Units

The table is `gate/MitosGate/Workflow/Units.lean`. It says what each unit depends on:

| Units | Count | Depends on, besides the salt |
|---|---|---|
| `lake test` suites | 52 | the suite's imports, its commands, its files |
| Cheat cases | 113 | the case, `Models/ToyRequire`, the core files that they import, the judging commands. The case that imports a file which the gate keeps out also depends on `core/Mitos/` |
| Plugins (`accept`) | 6 | the plugin, its own model, the core files that they import, the judging commands |
| Mutant suites | 5 | all of `core/`, all of `eval/mutants/` |
| Scorecard fixtures | 3 | the fixture, the scorer and what it imports |
| Whole checks | 6 | their folders (What must stay whole) |

The times on this page are of 279 units, when there were 5 plugins and each of 93 mutant cases was a unit.
The mutant cases are one unit now, the suite `Prepare`, which already ran them together: they share a build
of about 28 s, so each alone would cost more than it could save.

A cheat case, plugin or fixture is a unit because its files are there. A suite needs a row, and
`prove` fails without one on every PR. Four suites are no unit and always run, because they ask about every tracked
file. The checks with no unit also always run: the
`rules` job, and the build, import, manifest, lint and script steps of the lanes. When `kernel` or `eval-1` has no unit left
to run, it also leaves out its core build or its lint, which `core` and `eval` do too.

`accept` already follows imports: gate 0 keeps only the core files that a plugin reaches
(`Surface.surfaceClosure`).

### Why a command's modules are enough

All commands are linked into one binary, so a change to any module changes its bytes. But a command can
only call code that its module imports. Three things could break that, and each needs a check:

- **Code that runs at start-up.** The `Audits` suite holds a closed list of the initializers in all modules
  of this repository that the binary holds. Three are there, in the vendored L4YAML. They run in every
  command, so a vendored revision that edits one of them has to be reviewed as a change to all commands.
  Lean also computes every constant that takes no argument at start-up. It can act on the program through
  unsafe code or a false axiom, so the list names every axiom that is not standard, and all unsafe code but
  what Lean generates.
- **Link-level replacement** by `@[export]`, which lets one module supply a symbol that another calls. The
  same list refuses any (`export_refused`), and names each `@[extern]`. There is one, in `WorkflowCli`, and
  it calls Lean's own runtime.
- **A suite that runs a command it did not declare.** In a view the gate itself refuses it (`UnitView.permits`).
  That finds a forgotten row. It does not see a command started with a cleared environment. The one helper
  of the suites that clears it (`TestSupport.offline`) starts no gate command. The gate clears it when
  `accept` starts `built-scan`, which the table therefore lists as a need of `accept`.

One gap stays. Without any of these, a constant that is computed at start-up can still write to standard
error (a panic, `dbgTrace`), take time or memory, or fail to end. One that does not end stops every
command, so CI sees it. The others change every command a little, and a cached pass does not see them.
Skipping started with this gap known (Decisions, 5). The nightly runs every unit, so it finds what the gap hides.

So the separate `mitos-judge` program of the first design is no longer needed.

### Keeping the graph honest

- **Files.** A unit runs in a view (`gate/MitosGate/UnitView.lean`): a folder with only its declared files,
  mounted over the checkout. It has a fresh Git history of those files, none of the checkout's Git objects,
  and what Lake built from only the modules it builds on. A read that nobody declared fails in the PR that
  adds it. The four suites with no unit run in the whole checkout. `check/run` has no view: its lane has
  no checkout, only the files that `runner-inputs.sh` packs and the build of this run.
- **Imports.** The selector reads headers with Lean's own parser, not a pattern match.
- **Order.** The base commit's code computes the keys, before any code of the PR runs.
- **Proof of coverage.** `prove` requires, for every suite of `lake test`, every plugin, every cheat case, the native gate tests and the `run/` suites, a pass in this
  run or its name in the list that `units-report` chose by the receipts. For the other units it requires that their lane
  succeeded, which skips by the same list (Skipping).
- **Any error** means that the unit runs.

### Receipts

The ledger is an artifact of a run of `unit-ledger.yml` on `main`, never the Actions cache, because a PR
could plant an entry there. The run follows each merge and each nightly. The end of a run that a bot started
does not start it, so a run of `ci.yml` that `main` starts is read at the next merge or nightly. For
each unit of `main` it keeps the receipt that has the unit's key, or takes a pass from one of these:

- **The merged PR's own green run.** GitHub's record of a run does not say which base it tested, so the name
  of one of its jobs holds the commit that it checked out. The run counts only when that commit has exactly
  the files of the merge. It counts once `gate` passed, because a job that only warns can end minutes later.
- **A run of `ci.yml` on `main`** that ended since the last ledger.

When a unit of `main` has a key and no receipt, `main` starts a full run of `ci.yml` at once. It starts none
when the commit already has a run on `main`, so a red run is not repeated, or when `main` has moved. While
`main` is red, each merge can start one. A unit that is still without a receipt runs in the
nightly. In a replay of the 40 merges up to 25 December 2026,
none needed one (one replay). Failures are never stored. A receipt expires after 7 days.

`main` computes every key itself, and what passed comes from GitHub's own list of the run's jobs. Nothing
that a PR's run wrote is read. A unit passed when the run's job `gate` did, one of its lanes ran, and each
of them that ran succeeded (`LaneResults.passed_iff`).

### Skipping

The job `units-report` of a pull request leaves the pull request's files for the base commit's, and builds the base
commit's gate. That gate reads the pull request's files as data, computes the keys, and lists each
unit whose name and key has a receipt in `main`'s newest ledger. The lanes and `prove` get this list. Any
problem there gives an empty list, so every unit runs. An older ledger is never used instead, because it can hold a
receipt of a unit that failed since. A failure on `main` counts once an update of the ledger has read it
(Receipts says when that is).

- **When the command `units` changes,** nothing is skipped, because the table and the code that makes the views
  are then not the ones that made the receipts.
- **A skipped unit is no new pass.** Its lane is green, but it did not run. So the job names the ledger that it
  used, and the next ledger takes no receipt from that run for a unit whose key that ledger held. Else a
  receipt could renew itself for ever. A run whose ledger is not known gives no receipts at all.
- **Runs on `main` and the nightly** skip nothing.
- **The built tree** of that job comes from the Actions cache, as in `build`. A pull request can plant an entry
  there that its own later runs restore, and Lake does not notice a changed binary. So code of a pull request
  that attacks its own run can choose the list. It can already forge the same run through `build` (Threat model).
- **The four suites with no unit** always run, one in each lane of `lake test`, so no lane is empty.
- **The plugin lane** still lints every plugin and its model, and its manifest names the skipped plugins, so `prove`
  refuses it when it skipped another set.
- **The cheat shards** split the cases that are left, by the same function in the runner and in `prove`. When fewer
  than three are left, some that could be skipped run too, so no shard is empty.
- **The runner lane** still checks its inputs. The `run/` suites have one key, so they all run or none does.
- **The lanes with no record.** `prove` knows the mutant suites, the fixtures, the kernel replay, the core contract,
  the oracles and the `run/` boundary only by the result of their lane. The lane skips a unit by the same list that `prove` gets, and
  its log names each one. The native gate tests have a record, which `prove` does not ask for when they are skipped.
- **The scorecard** scores every fixture or none, because the comment on the pull request compares it with `main`'s. With
  none scored, no comment is posted.

### Nightly

It runs every unit with no ledger, in the run of `ci.yml` that it starts, and most of them again from a cold
tree in its job `full`. If a unit fails and has a receipt for the same key, the next update of the ledger
empties it and names the receipt. A red lane counts as a failure of each of its units, and a red `full` as a
failure of every unit, so this empties the ledger more often than it has to.

### Shadow mode

A job of `unit-ledger.yml` compares runs with the ledger from before the update. It
reads the runs of `ci.yml` and the nightly that ended since that ledger, with each attempt of a run (5 at most). A cache of
every unit would skip a unit whose key the ledger held. When a job that ran such a unit failed, the report names it, and a
person reads the log: a job runs many units and other steps, and GitHub does not say which one failed.

It reads PRs of this repository only, and the newest 50 runs. It leaves out a run in which no lane started, and
it names each other run that it did not compare, also one that it had no time for. It is a warning on `main`'s job, so PR runs are not longer. It
is a job of its own, because it reads the files of PRs, and its failure does not touch the ledger.

A unit that the run skipped is no suspect. PR runs skip most units with a receipt, so a wrong skip shows mainly in
the runs on `main` and in the nightly.

## What must stay whole

About 15 of the 78 minutes. These still get one key each, so they are skipped when nothing they read
changed.

| Check | Time | Reruns in | Why it is not split |
|---|---|---|---|
| Kernel replay (`lake check`) | 161 s | 28% | It exports core with the library code it uses and replays that as one file. Replaying single modules works, but it would trust the libraries and skip the sandbox, which is a weaker check |
| `Packages` mutant suite | 283 s | 38% | One scenario on a copy of all of core |
| `run/` suites | 150 s | 52% | They run the whole program end to end |
| Go and Lean oracles | 140 s | 29% | Mostly Go, and one script |
| `Gen` and `Refute` mutant suites | 57 s | 38% | They work on the whole proof set |
| `Audits` and `Reachability` suites | 50 s | 62% | They ask about every module, so every module is an input |
| `run-boundary`, native gate tests | 52 s | 38% | Each checks a whole folder |

Three kinds of check always run, and are cheap: `rules`, `build` and `prove`. So does the check that `prove` has a
pass or a skip for each suite of `lake test`, plugin and cheat case. "Some mutant breaks every obligation" is a check of the mutant suite
`Prepare`. Every case and all of core are in the key of that suite, so it runs whenever the set changes.

## What is proved, and what is assumed

The model is in `gate/MitosGate/Workflow/UnitCache.lean`, the encoding and the reader of a checkout are
in the folder beside it, and the units are in `Units.lean`. The proofs use only `propext`, `Quot.sound` and `Classical.choice`, and
Mathlib's `ReflTransGen` and `Set.InjOn`.

| Theorem | In words |
|---|---|
| `gate_eq_full` | The cached gate and the full run give the same verdict, also when the ledger holds receipts of units that no longer exist |
| `skip_eq_full` | So does a gate that skips only some of the units with a receipt, as CI does |
| `mem_skips` | A skipped unit has a receipt that counts, for its own name and its key now |
| `skipped_or_passed` | When `prove` accepts, every suite of `lake test` passed in this run or is skipped by name |
| `verified_shards` | When `prove` accepts, each plugin was judged in this run or is skipped by name |
| `recorded_or_skipped` | When `prove` accepts the cheat shards, each case was judged in this run or is skipped by name |
| `le_length_kept` | Each shard has a case, whatever is skipped, when the corpus has at least one for each |
| `not_mem_ran`, `new_of_mem_passes` | A unit that a run can have skipped gets no receipt from it |
| `input_eq_iff` | What a key hashes is the same exactly when nothing the unit reaches changed, at any depth |
| `input_isSome_iff` | A key is missing only when a file is |
| `encode_injective` | Different inputs give different texts to hash |
| `node_spec` | A file's dependencies are exactly the tracked files it imports, and any other import is a plain name under a pinned library's root |
| `honest_cons`, `settle_honest` | Storing a pass keeps the ledger honest, and so does a whole update |
| `read_render`, `read_cut` | A ledger is read back as it was written, and one that was cut anywhere is not read |
| `held_next` | An update loses no receipt that still counts |
| `settle_failed` | A unit that fails under a key that a receipt says passed empties the ledger |
| `receipt_of_not_missing`, `missing_eq_nil` | The list of units with no receipt is empty when each unit with a key has one, and a unit that it leaves out has one |
| `suspects_eq_nil`, `mem_suspects` | The report names no failed job exactly when no unit that a cache would skip failed |
| `mem_passes`, `passed_iff` | A receipt comes only from a green run in which the unit's lanes ran and passed |
| `export_refused`, `unlisted_refused` | A program with an exported symbol, or with an `@[extern]`, an initializer, unsafe code or an axiom that the list lacks, fails |
| `listed` | Every file that belongs to a unit by its place has that unit, but for the four suites that always run |
| `problems_eq_nil` | An accepted table has one row for every other suite and command, and no two of its units share a name |
| `shared_mem` | Every unit depends on every input of the salt |
| `key_sound` | Units that the report calls unchanged reach the same files in both commits |

| Assumption | What supports it |
|---|---|
| A unit's verdict depends only on its dependencies (`Check.sees`) | The sandbox, the checks above, and the nightly for the network, clock and runner image |
| The same inputs give the same verdict | The nightly. A flaky test breaks it |
| No two units share a name, counting every unit that still has a receipt | `Suite.Units` checks the units of one commit. A unit's name is its path, and how a path is run is fixed by files in its key, so a retired name that comes back with the same key is the same run |
| Every receipt records a real pass | Only a `main` run writes the ledger |
| SHA-256 gives no two texts that CI hashed the same digest | Standard. No hash of bounded length is injective on every text, so the theorem names only these |

`Check.sees` is the weak point. The proof cannot show that a declared list is complete, only that the
cache is right when it is. The shell and YAML around the model are glue, and tests cover them.

### Threat model

In scope: a PR that plants or edits a receipt; a PR that hides a dependency to skip a unit; a unit that
reads an undeclared tracked file or runs an undeclared command; a red `main`; a missing or malformed
ledger; a fork's branch named `main`.

Out of scope: someone who can already push to `main` or change `.github/` with the owner's merge; a
compromised GitHub or runner image; PR code that forges its own run's evidence, which today's `prove`
does not stop either, also by a planted entry of the Actions cache, which `build` and `units-report` restore.

## Options I rejected

- **One key per function or declaration.** golangci-lint does not do this either. Lean's tactics, simp
  sets and instances reach across a file, so a declaration's real inputs are its whole module and imports.
- **Ignore comment and proof edits by keying on compiled code.** In seven merges that touched judging
  code, the compiled code changed every time, even for "Correct comments" and "Shorten the hand proofs".
- **Keep the gate binary as one input.** Simpler, but it loses most of the gain (see the table).

## Stages

Each is one PR or a few. All touch paths the owner merges.

1. **Fix the backstop.** Built in #1514. The canary's verdict is still open.
2. **Compute the graph and report.** The keys and their proof in Lean. The `units-report` job of a PR says
   what a cache would skip, with the base commit's code, and every check still runs. This tests the
   savings table on real PRs. Built.
3. **Isolate units.** Declared commands and files, the sandbox, and the `@[export]` check. Built. Useful alone,
   because it finds hidden dependencies.
4. **Receipts in shadow mode.** Write the ledger on `main`, and compare runs with it. Built. The comparison goes on, and is
   counted at 100 PR runs and 7 nightlies, but stage 5 does not wait for it (Decisions, 5).
5. **Skip on receipts,** suites first, then plugins, the `run/` suites and cheat cases, then
   mutants, scorecard fixtures and the other whole checks. Built. Then split `Extract`.

Tests for stage 5, each of which must make the unit run or `prove` fail: one changed byte in an import
two levels down; a changed file mode; a new import; a missing module; an import cycle; a receipt of
another unit; a receipt from a PR run or from a fork's `main`; a truncated ledger; a base whose unit
failed; a unit with no receipt.

## Decisions

Accepted by the owner on 23 December 2026, and unchanged here:

1. `main` reuses the merged PR's green run as a receipt when the keys are equal.
2. A docs-only PR skips every unit, as today, even with no receipt. `gate_eq_full` does not cover this.
3. A receipt expires after 7 days.

Accepted on 24 December 2026:

4. There is no second trusted program. The first design split out `mitos-judge`. This one keeps one gate
   binary, with the three checks in Design instead.

Accepted on 25 December 2026:

5. Skipping starts before the comparison of stage 4 has its 100 PR runs and 7 nightlies, and with the gap of
   start-up code open. This is an experimental project, so a wrong skip is fixed when the nightly or the
   comparison finds it.
