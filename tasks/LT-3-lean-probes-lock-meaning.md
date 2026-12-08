# tasks/LT-3-lean-probes-lock-meaning.md

phase: 2 (Lean test architecture redesign, #893; milestone 14)
goal: `lake test` runs every assertion of `gate/YamlViewProperty.lean`, `gate/yaml-view-test.sh`, `gate/judgment-test.sh`, `gate/outcome-test.sh`, `gate/model-files-test.sh` and `gate/lock-meaning-test.sh` in five suites under `gate-test/MitosGateTest/Suite/`, none dropped or weakened, `LockMeaning` edits only isolated copies of the core so no suite writes the repository's `core/` or `statements.lock`, and the six files are deleted.
statement: none (tooling task)
touches: gate-test/MitosGateTest/Workspace.lean, gate-test/MitosGateTest/Registry.lean, gate-test/MitosGateTest/Suite/YamlViewProperty.lean, gate-test/MitosGateTest/Suite/Judgment.lean, gate-test/MitosGateTest/Suite/OutcomeKernels.lean, gate-test/MitosGateTest/Suite/ModelFiles.lean, gate-test/MitosGateTest/Suite/LockMeaning.lean, gate-test/MitosGateTest/Suite/ChildTimeout.lean, gate/YamlViewProperty.lean (deleted), gate/yaml-view-test.sh (deleted), gate/judgment-test.sh (deleted), gate/outcome-test.sh (deleted), gate/model-files-test.sh (deleted), gate/lock-meaning-test.sh (deleted), docs/process.md, tasks/LT-3-lean-probes-lock-meaning.md, ops/runs/
must_not_touch: statements.lock, models.lock, core/, eval/cheats/, gate/ (but deleting the six files), .github/, lakefile.toml
checks: LAKE_NO_CACHE=1 lake build mitos-gate mitos-test +MitosGate.Land.Fifo.Fixtures, lake build, the six old files run at 9ea9da2 as the baseline, lake test (14 suites; the five that take the six files' assertions 54 checks, and `ChildTimeout` 2), lake test -- --jobs 4 --shard 0/1 --record-dir DIR then mitos-gate suites verify --prefix lean-tests, git status after lake test (no change under core/ or to statements.lock), find core/.lake/packages core/.lake/build -newer <start> after LockMeaning (empty), one mutant per new suite, lake exe mitos-gate imports, lake exe mitos-gate runlog, .github/scripts/ci-lane.test.sh, .github/scripts/cheat-shard.test.sh, python3 -I .github/scripts/gate-tests.test.py, .claude/scripts/plan-tasks.test.sh, .claude/scripts/pre-pr-check.sh
budget: 15 iterations · 3h wall · 1.5M tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context
- Wave 3 of the Lean test architecture redesign tracked in [#893](https://github.com/kitimark/mitos/issues/893) and milestone [#14](https://github.com/kitimark/mitos/milestone/14), implementing issue [#891](https://github.com/kitimark/mitos/issues/891). It follows LT-2 ([#929](https://github.com/kitimark/mitos/pull/929), `tasks/LT-2-lake-test-driver.md`) and LT-2b ([#931](https://github.com/kitimark/mitos/pull/931), `tasks/LT-2b-lint-test-split.md`). LT-2 deferred `Workspace.withIsolatedCore`, `Workspace.runLean` and process-group timeouts here (`deferrals:` of LT-2, comment on #891).
- The owner's rule of 8 Dec (#893, #891): the PR that moves a case into `lake test` deletes its old copy, and the moved cases run in CI's `lean-tests-0` lane, which `prove` verifies with `mitos-gate suites verify --prefix lean-tests`. All six files move whole, so all six are deleted.
- Touches owner-kept paths (`gate-test/`, `gate/`, `docs/process.md`), so the owner merges.

## Design
depth: build
revisit_when: none
modules:
- `gate-test/MitosGateTest/Workspace.lean` (+~150 lines): `runProc` and `runGate` take `timeoutMs`; with it the child starts its own session and its process group gets SIGKILL at the bound, as `CheatsRun.runChild` does. `findOnPath`, `runLean` (`lean --run` with the driver's environment and a timeout). `IsolatedCore` with `withIsolatedCore` (copies the root and core `lakefile.toml` and `lake-manifest.json`, `lean-toolchain`, `statements.lock`, `core/Mitos/` and `core/.lake/build` with `cp -a`, and links `core/.lake/packages`), `lake` (in the copy's `core/`, `LAKE_NO_CACHE=1`, no inherited `LEAN_PATH`), `buildSpec` (`lake build +Mitos.Core.Spec:olean`, the target `mitos-gate`'s `needs` names), `leanPath` (`lake env printenv LEAN_PATH` in the copy, checked by `checkLeanPath`), and `runGate` (the gate binary in the copy's root with that `LEAN_PATH`).
- `gate-test/MitosGateTest/Suite/YamlViewProperty.lean` (~125 lines): `gate/YamlViewProperty.lean`'s generator, walk and invalid trees, copied; `verify` returns its failure instead of throwing. 10 checks: the 4000 trees, the lookup and leaf counts the old line printed (116130 and 26851), and one per invalid tree.
- `gate-test/MitosGateTest/Suite/Judgment.lean` (~175 lines): the stand-in `lake` of `judgment-test.sh`, copied; the case table moves into the suite and is written into the probe, which `runLean` runs with the stand-in first on `PATH`. 17 checks: one per case, and the two excerpts.
- `gate-test/MitosGateTest/Suite/OutcomeKernels.lean` (~65 lines): reads Lake's `CLI/Check.lean` from `Lean.findSysroot` and `Accept.Outcome.kernels` in process. 4 checks, the old four.
- `gate-test/MitosGateTest/Suite/ModelFiles.lean` (~125 lines): `Accept.provenance` in process with its output captured, then the gate binary (`runGate`, 60 s, as `timeout 60` bounded it) on a scratch copy of the example workspace. 10 checks: the captured inputs and the nine refusals and lock writes.
- `gate-test/MitosGateTest/Suite/LockMeaning.lean` (~315 lines): the ten cases of `lock-meaning-test.sh`, each on a fresh `withIsolatedCore` copy, with the Python edits written as `replaceFirst`, `sorryAiBinding` and `linesGoBody`, and the `diff | awk | sort -u` pipeline as `changedIds`. 13 checks: the ten, a base check that a copy builds and locks, a check that `checkLeanPath` refuses a `LEAN_PATH` with the repository's core build or without the copy's, and a check that the repository's five edited core sources and `statements.lock` are byte for byte as before the suite.
- `gate-test/MitosGateTest/Suite/ChildTimeout.lean` (~50 lines): 2 checks of `runProc`'s bound, with `Suite.CheatsRunner`'s grandchild and process scan: a `bash` child that ignores SIGTERM and leaves a grandchild that ignores it too is killed at 1 s with exit 137, the note and both gone, and a child that ends in time keeps its exit code and output. It pins the timeout the other suites rely on, which no case of the six files covered.
- `gate-test/MitosGateTest/Registry.lean`: the six suites join `all`.
- Deleted: `gate/YamlViewProperty.lean`, `gate/yaml-view-test.sh`, `gate/judgment-test.sh`, `gate/outcome-test.sh`, `gate/model-files-test.sh`, `gate/lock-meaning-test.sh`. The `gate-tests` lanes read `gate/*-test.sh` by glob (`gate-tests.py`, `SuitesVerify.gateScripts`), so they now run 19 scripts; no CI step, script, pin or inventory names the six files, so `ci-lane.sh`, `ci-lane.test.sh`, `cheat-shard.test.sh`, `gate-tests.py` and `lake-no-cache-check.py` are unchanged.
- `docs/process.md`: the `lake test` row names the five suites and the isolation.
types:
- `MitosGateTest.Workspace.IsolatedCore`
statements:
- `MitosGateTest.Workspace.IsolatedCore.checkLeanPath_eq_ok`
reuse: the code and case data of the six deleted files; `MitosGate.Accept.{Config, provenance, isModule, Outcome.kernels}`, `MitosGate.CheatsRun.copyTree`, `MitosGate.{copyFile, trim, flushParentStdoutBeforeChild}`, `MitosGate.Yaml.{Node, Doc, Leaf, Seg, Scalar}`, `MitosGateTest.Workspace.{runProc, runGate}`, `IO.FS.withTempDir`, `IO.FS.withIsolatedStreams`, `Lean.findSysroot`.
library: none. `checkLeanPath_eq_ok` characterizes this file's own definition with `Init`'s `List.find?`, `List.mem_of_find?_eq_some`, `List.find?_some`, `List.find?_eq_none` and `List.any`; the other helpers use `Init`'s `List.mergeSort`, `List.eraseDups`, `List.erase`, `String.splitOn` and `System.SearchPath.parse`, and restate no library definition: they read files, run processes, or port a shell pipeline over this repository's lock text.
fixtures: the 54 checks of the five suites that take the six files' assertions, and the 2 of `Suite.ChildTimeout`.
threat_model:
- In scope:
  - The move: each assertion of the six deleted files has a check in a new suite that fails when it fails, and none is dropped, relaxed or changed. Checked by running the six files at 9ea9da2 and the five suites at this head and mapping the results one to one (yaml-view 1 line with 4000 trees and 8 refusals to 10 checks, judgment 15 cases and 2 excerpt diffs to 17, outcome 4 to 4, model-files 9 `ok` lines and the provenance probe to 10, lock-meaning 10 to 10 of 13), and by one mutant per suite that turns its checks red.
  - `IsolatedCore.checkLeanPath`: `checkLeanPath_eq_ok` (it returns `lp` exactly when no entry is in the repository's core build and one entry is the copy's build).
  - `LockMeaning` writes nothing under the repository: every edit and build is in a `withIsolatedCore` copy, a check compares the repository's edited sources and `statements.lock` before and after the suite, and the measurement below found no file under `core/.lake/packages` or `core/.lake/build` newer than the run's start.
- Out of scope:
  - IO adapters, which no kernel theorem can state: `withIsolatedCore`, `IsolatedCore.{lake, buildSpec, leanPath, runGate}`, `runLean`, `findOnPath`, and the timeout loop of `runProc`. The suites run them on the real tree in CI, and `Suite.ChildTimeout` runs the timeout on both sides (the mutant that drops `child.kill` turns it red after 30.8 s).
  - The text ports `changedIds`, `replaceFirst`, `sorryAiBinding`, `linesGoBody` (`LockMeaning`) and `bundledBlock`, `namedKernel`, `externalKernels` (`OutcomeKernels`): ports of `diff | awk | sort -u`, Python and `sed`/`grep` pipelines; the cases run them on the real core and the real Lake source, and the mutant that skips the rebuild turns nine `LockMeaning` cases red.
  - A permission-level read-only `core/.lake/packages`: the copy links the shared directory and changes no mode bits, because the container runs as root, where mode bits do not stop a write, and because other workspaces share the directory. Lake writes there only when a package's trace is stale, which the build lanes would show first.
  - The strength of the cases themselves: they are `main`'s, unchanged.
  - Running the suites in parallel threads of one process (`--jobs 4`): `Judgment`, `ModelFiles` and `LockMeaning` write only under their own scratch directories, `ModelFiles` captures `provenance`'s output with `IO.FS.withIsolatedStreams`, and the driver prints the logs after every suite ends.
  - External tools: Lake, `lean`, `bash`, `git`, `cp`, `ln`, `mkfifo`, `chmod`.
- Compiled code: `gate-test/` is test code outside `MitosGate.SuitesAudit`; this PR adds no `implemented_by`, `extern`, `init`, `csimp`, `partial` or `unsafe`, and no metaprogram. `sorry` appears only in the text `LockMeaning` writes into its copies.
cut_line: ships the five suites, `Suite.ChildTimeout`, their registration, the three `Workspace` helpers LT-2 deferred with `checkLeanPath_eq_ok`, and the deletion of the six files with the `docs/process.md` row. Task files and run logs of finished tasks are records and keep the old names.
deferrals:
- From LT-2 (#890): `Workspace.withIsolatedCore`, `Workspace.runLean` and process-group timeouts, which this row adds.
owner_decisions: confirmed in #893 (milestone 14); waves 3 and 4 approved by the owner on 8 Dec 2026; the owner's rule of 8 Dec that each wave deletes the old copy of every case it moves and runs the moved cases in the `lean-tests` lane.
choices:
- `LockMeaning` gives each case a fresh copy rather than restoring one copy between cases, as the script restored the live tree. No restore step can go wrong, and the last case, "lock --check passes on the restored tree", becomes "lock --check passes on an unchanged copy of the core", which also checks that a copy reproduces the repository's lock.
- The copy's `LEAN_PATH` comes from `lake env` in the copy's `core/` with `LEAN_PATH` unset, instead of rewriting the driver's: it then names only the copy's build, the shared packages and the toolchain, and `checkLeanPath` refuses anything else.
- `Judgment` keeps a child `lean --run` probe: `Accept.runComparator` runs `lake` from the `PATH` of its own process, and Lean has no call that changes the running process's environment. The other probes (`OutcomeKernels`' `#eval`, `ModelFiles`' `Inputs.lean`, `YamlViewProperty`) run in process.
- The `macro_rules` case's info line (26 pre-canonical lines moved) was printed, not asserted, and is not kept; the check still requires more than zero.
- `YamlViewProperty` pins the two counts its old `PASS` line printed. They follow from the test's own generator and walk once the trees pass, so a generator that stops producing nested trees turns the check red.
measurements: `lock-meaning-test.sh` took 4 min 24 s on the 4-core container at 9ea9da2, and `lake test -- --suite LockMeaning` 4 min 9 s at this head, one run each. The first build in a fresh copy replays every module and builds nothing (3.2 s); a one-line edit of `Graph.lean` rebuilds the spec in 9.2 s; a lock run takes about 10 s. `find core/.lake/packages core/.lake/build -newer <start>` after the suite: no file. The other four suites run in 4 s together, against about 42 s for their scripts.

## Done when
- [x] all `checks` pass locally
- [x] the six files deleted; no line outside `tasks/`, `ops/runs/` and `gate/watch-fixtures/` names them
- [x] no `sorry`, no new axioms
- [x] each in-scope function of `threat_model` has its characterizing theorem, proved
- [x] run-log record written (ops/runs/)
