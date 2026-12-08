# tasks/LT-4-cli-audit-suites-hygiene.md

phase: 2 (Lean test architecture redesign, #893; milestone 14)
goal: `lake test` runs every case of `gate/lock-header-test.sh`, `gate/land-closes-test.sh`, `gate/cheats-shard-test.sh`, `gate/imports-test.sh` and `gate/watch-test.sh`, and the `suites verify` receiver cases of `.github/scripts/gate-tests.test.py`, in seven suites under `gate-test/MitosGateTest/Suite/`, none dropped or weakened; the five scripts and the four moved Python tests are deleted; and `Suite.Reachability` fails `lake test` when a remaining `gate/*-test.sh` runs a Lean probe or builds a `MitosGate` module.
statement: none (tooling task)
touches: gate-test/MitosGateTest/Workspace.lean, gate-test/MitosGateTest/Registry.lean, gate-test/MitosGateTest/Suite/LockHeader.lean, gate-test/MitosGateTest/Suite/LandCloses.lean, gate-test/MitosGateTest/Suite/CheatsShard.lean, gate-test/MitosGateTest/Suite/Imports.lean, gate-test/MitosGateTest/Suite/WatchCli.lean, gate-test/MitosGateTest/Suite/WatchAudit.lean, gate-test/MitosGateTest/Suite/SuitesVerifyGateTests.lean, gate-test/MitosGateTest/Suite/SuitesVerify.lean, gate-test/MitosGateTest/Suite/Reachability.lean, gate/lock-header-test.sh (deleted), gate/land-closes-test.sh (deleted), gate/cheats-shard-test.sh (deleted), gate/imports-test.sh (deleted), gate/watch-test.sh (deleted), gate/lake-no-cache-check.py, .github/scripts/gate-tests.test.py, docs/process.md, tasks/LT-4-cli-audit-suites-hygiene.md, ops/runs/
must_not_touch: statements.lock, models.lock, core/, eval/cheats/, gate/MitosGate/, gate/ (but deleting the five scripts and one line of lake-no-cache-check.py), .github/workflows/, .github/actions/, lakefile.toml
checks: LAKE_NO_CACHE=1 lake build, the five scripts and `gate-tests.test.py` run at 79fcb0a as the baseline, lake test (21 suites; the seven new suites 427 checks, `Reachability` 32), lake test -- --jobs 4 --shard 0/1 --record-dir DIR then mitos-gate suites verify --prefix lean-tests, a planted probe in two remaining scripts (Reachability red), mutants of the gate binary and of `lean` (each new suite red), lake exe mitos-gate imports, lake exe mitos-gate runlog, bash gate/lake-no-cache-test.sh, .github/scripts/ci-lane.test.sh, .github/scripts/cheat-shard.test.sh, python3 -I .github/scripts/gate-tests.test.py, .claude/scripts/plan-tasks.test.sh, .claude/scripts/pre-pr-check.sh
budget: 15 iterations · 4h wall · 2M tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context
- Wave 4 of the Lean test architecture redesign tracked in [#893](https://github.com/kitimark/mitos/issues/893) and milestone [#14](https://github.com/kitimark/mitos/milestone/14), implementing issue [#892](https://github.com/kitimark/mitos/issues/892). It follows LT-3 ([#935](https://github.com/kitimark/mitos/pull/935), `tasks/LT-3-lean-probes-lock-meaning.md`).
- The owner's rule of 8 Dec (#893, #892): the PR that moves a case into `lake test` deletes its old copy, and the moved cases run in CI's `lean-tests-0` lane, which `prove` verifies with `mitos-gate suites verify --prefix lean-tests`. The five scripts move whole and are deleted; of `gate-tests.test.py`, the four tests that run only `mitos-gate suites verify` move and are deleted, and the tests of the Python executor stay (see `choices:`).
- #932, #933 and #934 are out of scope.
- Touches owner-kept paths (`gate-test/`, `gate/`, `.github/`, `docs/process.md`), so the owner merges.

## Design
depth: build
revisit_when: none
modules:
- `gate-test/MitosGateTest/Workspace.lean` (+14 lines): `runOk` (run a command, throw on a nonzero exit), `has` (substring test) and `chomp` (drop trailing newlines, as `$(...)` does).
- `gate-test/MitosGateTest/Suite/LockHeader.lean` (~105 lines): 12 checks, the script's 12 `ok` lines. It writes the script's lock copies (`good`, `line1`–`line3`, `drop`, `empty`, `nonl`) in a scratch directory, with the core sources, both manifests and a link to `core/.lake/packages` beside `good` and `line1`, and runs `mitos-gate lock --check` on each with the driver's `LEAN_PATH`: exit 2, the copy's bytes unchanged and no `wrote statements.lock` for each refusal.
- `gate-test/MitosGateTest/Suite/LandCloses.lean` (~110 lines): 16 checks, one per `expect` id of the script, on pull and issue JSON written with `Lean.Json`.
- `gate-test/MitosGateTest/Suite/CheatsShard.lean` (~205 lines): 20 checks, the script's 20, in its order: shard listing, complete and partial shards, the aggregate and each refusal.
- `gate-test/MitosGateTest/Suite/Imports.lean` (~300 lines): 156 checks, the script's 155 counted cases and its uncounted check that a package name is read from `lake-manifest.json`. The vendored parser's name is built as `"L4" ++ "YAML"`, because the seam scan of `mitos-gate imports` refuses that name in any file under `gate-test/`.
- `gate-test/MitosGateTest/Suite/WatchCli.lean` (~600 lines): 128 checks, the script's cases of `watch unanswered` and of the test-only `watch read`, `watch argv` and `watch replay`, on `gate/watch-fixtures/` and fixtures the suite writes. `jq` stays the independent oracle, as in the script (`posts-336/jq-7dfd6cb.jq`, the routes oracle and `jq -c` rendering).
- `gate-test/MitosGateTest/Suite/WatchAudit.lean` (~240 lines): 23 checks, the script's audit cases: `Watch.olean` is in the gate's build, the audit on `MitosGate.Watch` finds exactly its 128 statements, each of 20 planted violations fails with that violation alone, and a copy of `Watch.lean` with an axiom planted does not build. Each case elaborates a scratch file with `lean` and the driver's `LEAN_PATH`, as `lake env lean` did, under a 600 s bound.
- `gate-test/MitosGateTest/Suite/SuitesVerifyGateTests.lean` (~300 lines): 72 checks, the `subTest` assertions of `gate-tests.test.py`'s `test_receiver_rejects_missing_tracked_source` (7), `test_status_and_schema_mutations` (12 job statuses, 3 run ids, 29 record mutations, a non-UTF-8 record and a restored record that verifies with `GITHUB_RUN_ATTEMPT=2`), `test_missing_extra_partial_and_symlink_evidence` (9) and `test_receiver_path_guards_and_large_shards` (5 path guards, the relative and trailing-slash directory, `..`, a leading dot and the `--shards` bound under 500 ms). The fixture is a Git checkout with numbered `gate/NN-test.sh` scripts and three shard directories with `record.tsv` and logs, written by hand.
- `gate-test/MitosGateTest/Suite/Reachability.lean` (+~170 lines): the layer hygiene check. `probeRuns`, `gateTarget`, `buildsGate`, `runsProbe`, `commands` (the commands of a shell line as word lists, with comments and quotes removed), `logicalLines` (backslash continuations joined) and `hygieneFindings` over `gate/*-test.sh`; one check on the real tree and 17 on scratch fixtures. 32 checks in all.
- `gate-test/MitosGateTest/Registry.lean`: the seven suites join `all`.
- `gate-test/MitosGateTest/Suite/SuitesVerify.lean`: module doc names `Suite.SuitesVerifyGateTests`.
- `.github/scripts/gate-tests.test.py`: the four receiver-only tests are deleted, with the `hashlib` and `time` imports they alone used; `Fixture.verify` keeps the one call shape the remaining tests use. 11 tests remain.
- `gate/lake-no-cache-check.py`: the `lock-header-test\.sh` alternative of `LAKE_STEP_RE` goes, since no step can name the deleted script.
- Deleted: `gate/lock-header-test.sh`, `gate/land-closes-test.sh`, `gate/cheats-shard-test.sh`, `gate/imports-test.sh`, `gate/watch-test.sh`. The `gate-tests` lanes read `gate/*-test.sh` by glob, so they now run the 14 scripts #892 lists.
- `docs/process.md`: the libraries paragraph names `Suite.Imports`; the `lake test` row names the seven suites and the hygiene rule; the `gate/<name>-test.sh` row no longer gives `gate/watch-test.sh` as its example and says the scripts test what lies outside Lean.
types: none
statements:
- `MitosGateTest.Suite.Reachability.buildsGate_iff`
- `MitosGateTest.Suite.Reachability.runsProbe_iff`
reuse: the code and case data of the five deleted scripts and the four Python tests; `MitosGateTest.Workspace.{runProc, runGate, git, writeFile}`, `MitosGate.DecideList.sortStrings`, `Lean.Json`, `IO.FS.withTempDir`, `Init`'s `Decidable (l₁ <:+: l₂)` instance.
library: `runsProbe` decides `<:+:` with `Init`'s instance (`List.isInfixOf_internal`), and `runsProbe_iff` reads it with `decide_eq_true_eq`. `buildsGate` has no library counterpart: it tests for `lake build` followed by a word that `gateTarget` accepts, a predicate on this repository's module names; `buildsGate_iff` characterizes it with `Init`'s list lemmas. `commands`, `logicalLines`, `stripComment` and `splitWhere` port a shell reading of this repository's scripts and restate no library definition; the suites' text helpers use `Init`'s `String.splitOn`, `List.mergeSort` and `List.filter`.
fixtures: the 427 checks of the seven new suites, and the 18 new checks of `Suite.Reachability`.
threat_model:
- In scope:
  - The move: each case of the five deleted scripts and each `subTest` assertion of the four deleted Python tests has a check in a new suite that fails when it fails, and none is dropped, relaxed or changed. Checked by running the scripts and the Python file at 79fcb0a and the suites at this head and matching names one to one (lock-header 12 to 12, land-closes 16 to 16, cheats-shard 20 to 20, imports 155 and its one uncounted check to 156, watch 151 to WatchCli 128 and WatchAudit 23, the Python receiver tests 72 to 72), and by mutants that turn the suites red.
  - The hygiene rule, as `runsProbe_iff` states it: a command whose words hold `lake env lean`, `lean --run` or `lean --stdin` as consecutive words, or `lake build` followed by a word that starts with `MitosGate` after any `+`, is a finding. It applies to each command of each logical line of each `gate/*-test.sh` that the `gate-tests` lanes run, as read by `commands` and `logicalLines`: commands split at `;`, `&`, `|`, `(`, `)`, backticks and braces, words split at blanks and redirections, quotes removed, comments dropped, and backslash continuations joined. The fixture checks pin each form.
- Out of scope:
  - Probes the shell builds at run time: a command or word held in a variable, an alias, a function defined in another file, `eval`, a sourced file, or a helper that a `gate/*-test.sh` script runs. None of the 14 remaining scripts or the other files under `gate/` and `.github/scripts/` names `lake env lean`, `lean --run`, `lean --stdin` or a `MitosGate` build target (grep at this head).
  - A Lean probe run by another program, such as Python or a heredoc for another shell.
  - Scripts outside `gate/*-test.sh`, and hidden files, which the lanes do not run.
  - IO adapters and text ports, which no kernel theorem can state: the suites' helpers that run processes and write fixtures, and the ports of the scripts' `sed`, `awk`, `grep` and `jq` pipelines. They run on the real tree in CI, and the mutants turn their checks red.
  - The strength of the cases themselves: they are `main`'s, unchanged.
  - Running the suites in parallel threads of one process (`--jobs 4`): each new suite writes only under its own scratch directory and reads the repository.
  - External tools: Lake, `lean`, `bash`, `git`, `jq`, `cp`, `ln`, `python3` (the executor tests that stay in `gate-tests.test.py`).
- Compiled code: `gate-test/` is test code outside `MitosGate.SuitesAudit`; this PR adds no `implemented_by`, `extern`, `init`, `csimp`, `partial` or `unsafe`, and no metaprogram. `sorry` appears only in text the suites write into scratch files.
cut_line: ships the seven suites, their registration, the hygiene check with `runsProbe_iff` and `buildsGate_iff`, the deletion of the five scripts and the four Python tests, and the `docs/process.md` lines. Task files and run logs of finished tasks are records and keep the old names.
deferrals: none
owner_decisions: confirmed in #893 (milestone 14); waves 3 and 4 approved by the owner on 8 Dec 2026; the owner's rule of 8 Dec that each wave deletes the old copy of every case it moves and runs the moved cases in the `lean-tests` lane.
choices:
- `gate/watch-test.sh` becomes two suites, `WatchCli` for the `watch` commands and `WatchAudit` for the Watch audit and its planted violations, which #892 named. The split keeps the 20 `lean` elaborations apart from the fast command cases, so `lake test -- --suite WatchCli` runs in seconds.
- The hygiene rule is wider than #892's three forms: any `lake env lean` (a file, not only `--run` or `--stdin`), plain `lean --run` and `lean --stdin`, and `MitosGate` targets with a `+` or a facet, `MitosGateTest` included. `watch-test.sh` ran `lake env lean` on a file, which #892's forms would have missed. No remaining script trips the wider rule, so there is no exception list.
- `jq` stays as the independent oracle in `WatchCli`, as in the script: a port of the two jq programs into Lean would make the oracle the same language as the code it checks.
- Of `gate-tests.test.py`, only the four tests that run nothing but `mitos-gate suites verify` move. The tests of the Python executor (`gate-tests.py run`), of the executor and receiver together, and of the workflow's text stay: they test Python and the workflow, which Layer 2 covers.
- `SuitesVerifyGateTests` writes its records by hand, as the Python tests did, rather than with the gate's own renderer, so a renderer bug cannot hide a receiver bug.
- `runsProbe` uses `Init`'s decision of `<:+:` rather than a hand-written infix test.
measurements: one run each on the 4-core container. `lake test -- --jobs 4 --shard 0/1 --record-dir DIR` with all 21 suites: 346 s at this head. The seven new suites alone, one at a time: LockHeader 23.7 s, LandCloses 4.1 s, CheatsShard 5.5 s, Imports 17.3 s, WatchCli 19.3 s, WatchAudit 43.7 s, SuitesVerifyGateTests 17.2 s (131 s in all); the five scripts at 79fcb0a took 22 s, 3 s, 1 s, 13 s and 72 s. CI's `lean-tests-0` lane took 3 min 35 s at 79fcb0a under a 30-minute bound, which is unchanged. `gate-tests.test.py` takes 19 s with its 11 remaining tests.

## Done when
- [x] all `checks` pass locally
- [x] the five scripts and the four Python tests deleted; no line outside `tasks/` and `ops/runs/` names the scripts
- [x] no `sorry`, no new axioms
- [x] each in-scope function of `threat_model` has its characterizing theorem, proved
- [x] run-log record written (ops/runs/)
