# tasks/LT-2-lake-test-driver.md

phase: 2 (Lean test architecture redesign, #893; milestone 14)
goal: `lake test` runs the Lean suites of `gate-test/` through the driver `mitos-test`, which `lake build` does not build and `mitos-gate` never imports; every module under `gate/MitosGate/` and `gate-test/MitosGateTest/` is compiled by `lake build` or `lake test`, and every suite file is registered (#243, item 4); CI's `lean-tests-0` lane records the run, and `prove` verifies the record with `mitos-gate suites verify --prefix lean-tests`.
statement: none (tooling task)
touches: lakefile.toml, gate/MitosGate/Imports.lean, gate/MitosGate/ImportsCli.lean, gate/MitosGate/SuitesVerify.lean, gate/MitosGate/SuitesCli.lean, gate-test/MitosGateTest/Suite.lean, gate-test/MitosGateTest/Plan.lean, gate-test/MitosGateTest/Workspace.lean, gate-test/MitosGateTest/Fixtures.lean, gate-test/MitosGateTest/Registry.lean, gate-test/MitosGateTest/Driver.lean, gate-test/MitosGateTest/Main.lean, gate-test/MitosGateTest/Suite/Driver.lean, gate-test/MitosGateTest/Suite/Reachability.lean, gate-test/MitosGateTest/Suite/SuitesVerify.lean, gate/imports-test.sh, gate/lake-no-cache-check.py, gate/yaml-read-test.sh, .github/scripts/ci-lane.sh, .github/scripts/ci-lane.test.sh, .github/scripts/cheat-shard.test.sh, .github/workflows/ci.yml, .github/CODEOWNERS, .claude/hooks/pr-state.sh, .claude/hooks/pr-state.test.sh, .claude/skills/kitimark-mode/SKILL.md, .agents/skills/kitimark-mode/SKILL.md, .agents/scripts/agents-roster.tsv, docs/process.md, README.md, tasks/LT-2-lake-test-driver.md, ops/runs/
must_not_touch: statements.lock, models.lock, core/, eval/cheats/, gate/LintTest.lean, gate/MitosGate/Base/, gate/vendor/
checks: LAKE_NO_CACHE=1 lake build mitos-gate mitos-lint-test mitos-test +MitosGate.Land.Fifo.Fixtures, lake build (does not build mitos-test), ldd .lake/build/bin/mitos-gate (no not found or /.elan/), lake test, lake test -- --jobs 4 --shard 0/1 --record-dir DIR then mitos-gate suites verify --prefix lean-tests, lake exe mitos-gate imports, lake exe mitos-gate lock --check, lake exe mitos-gate runlog, lake exe mitos-lint-test, bash gate/imports-test.sh, bash gate/lake-no-cache-test.sh, bash gate/workflow-test.sh, bash gate/workflow-pins-test.sh, bash gate/cheats-shard-test.sh, bash gate/cache-logs-test.sh, .github/scripts/ci-lane.test.sh, .github/scripts/cheat-shard.test.sh, .github/scripts/cache-key.test.sh, .github/scripts/ci-trust.test.sh, python3 -I .github/scripts/gate-tests.test.py, .claude/hooks/pr-state.test.sh, .claude/scripts/plan-tasks.test.sh, .claude/scripts/pre-pr-check.test.sh, python3 .agents/scripts/agents-skills.py check
budget: 20 iterations · 3h wall · 1.5M tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context
- Wave 2 (LT-2) of the Lean test architecture redesign tracked in [#893](https://github.com/kitimark/mitos/issues/893) and milestone [#14](https://github.com/kitimark/mitos/milestone/14), implementing issue [#890](https://github.com/kitimark/mitos/issues/890). Wave 1 is [#897](https://github.com/kitimark/mitos/pull/897) (`tasks/LT-1-proved-suite-admission.md`).
- #916 deleted the review machinery and `mitos-ordinary-test`, and #906 moved every CI command into `.github/scripts/ci-lane.sh`, so the `lean-tests` job of #890 is a lane of the `lane` matrix.
- Touches owner-kept paths (`gate/`, `.github/`, `lakefile.toml`, `.claude/`, `docs/process.md`), so the owner merges.

## Design
depth: build
revisit_when: none
modules:
- `lakefile.toml`: `testDriver = "«mitos-test»"`, `[[lean_lib]] MitosGateTest` (`srcDir = "gate-test"`, `globs = ["MitosGateTest.+"]`), `[[lean_exe]] mitos-test` (`root = "MitosGateTest.Main"`, `supportInterpreter = true`, `needs = ["mitos-gate"]`). `defaultTargets` stays `["mitos-gate"]`.
- `gate/MitosGate/Imports.lean` (+~40 lines): `Layer.gateTest` for the row `gate-test/`, open on the libraries like `.gate` (the Libraries rule's default; no reason to close it), allowing `Init`, `Std`, `Batteries`, `Mathlib`, `Lean`, `MitosGate` and `MitosGateTest`. `testRoot`, `rootHead`, and the three firewall theorems.
- `gate/MitosGate/ImportsCli.lean` (+~15 lines): `imports` also checks `gate-test/`, and `checkTestSeam` refuses any mention of the vendored parser there, with no exemption by path. The summary line names `gate-test/`.
- `gate/MitosGate/SuitesVerify.lean` (+~40 lines): `InventorySpec`, `gateScripts`, `leanSuites`, `inventoryFor` and its theorem.
- `gate/MitosGate/SuitesCli.lean` (~±60 lines): `discoverInventory` reads the inventory `inventoryFor` names; a prefix with none is refused (exit 2). The `gate-tests` inventory reads as before.
- `gate-test/MitosGateTest/Suite.lean` (~70 lines): `this_module%`, `SuiteId`, `Context`, `CheckStatus`, `CheckResult`, `CheckM`, `Suite`, `expect*`.
- `gate-test/MitosGateTest/Plan.lean` (~130 lines, copies `SuitesCli.parseVerifyGo`): `Options`, `parseArgs` (`--list`, `--suite`, `--shard k/n`, `--jobs N`, `--record-dir DIR`), `selectSuites`, `selectSuites_shard_partition`, decide fixtures.
- `gate-test/MitosGateTest/Workspace.lean` (~50 lines): `gateBin`, `runProc`, `runGate`, `git`, `writeFile`. Scratch directories use `IO.FS.withTempDir`.
- `gate-test/MitosGateTest/Fixtures.lean`: imports `MitosGate.CheatsFixture`, `MitosGate.Land.Fifo.Fixtures`, `MitosGate.LandCloses.Fixtures` and `MitosGate.LockCases` (which imports the three `LockFixture*` modules), every fixture module on `main`.
- `gate-test/MitosGateTest/Registry.lean`: `all` and `all_modules_nodup`.
- `gate-test/MitosGateTest/Driver.lean` (~150 lines): the driver, `Driver.run` on a `Config` (root, registry, `GITHUB_RUN_ID`). It runs the selection in path order, `--jobs` at a time, prints each suite's log, and with `--record-dir` writes `record.tsv` through `SuitesRecord.renderRecord` and `NNN.log`, after reading the identity and the suites' digests before and after the run.
- `gate-test/MitosGateTest/Main.lean`: the executable's `main`, `Driver.run` on `Registry.all` from the current directory; it also imports `MitosGateTest.Fixtures`.
- `gate-test/MitosGateTest/Suite/Driver.lean` (~125 lines): 20 cases of the driver, run in-process on suites of its own in a scratch checkout with its output captured (`IO.FS.withIsolatedStreams`): failed, empty and throwing suites, order, exit codes, `--list`, `--suite`, an empty selection, and the record, which `mitos-gate suites verify` accepts after a passing run and refuses after a failed one; no record without `GITHUB_RUN_ID`, into an existing directory, or when a suite file changes during the run.
- `gate-test/MitosGateTest/Suite/Reachability.lean` (~150 lines): the reachability and registration findings on the real tree, and 13 fixture trees.
- `gate-test/MitosGateTest/Suite/SuitesVerify.lean` (~150 lines): 18 end-to-end cases of `mitos-gate suites verify` on scratch Git checkouts.
- CI: `ci-lane.sh` builds `mitos-test` in `build` and adds the lane `lean-tests-0` (`lake test -- --jobs 4 --shard "$1/$lean_test_shards" --record-dir "$out"`); `ci.yml` adds the lane to the matrix and a `prove` step `mitos-gate suites verify --prefix lean-tests --job "lane=${LANES:-}" --shards 1 lean-test-logs/lean-tests-0`; `ci-lane.test.sh` and `cheat-shard.test.sh` pin both; `lake-no-cache-check.py` gains a `lake test` mutation. `gate/yaml-read-test.sh` (`lake build MitosGate.Yaml`) is deleted: `mitos-gate` imports `MitosGate.Yaml`, and `Suite.Reachability` fails if that stops.
- Trust: `gate-test/` joins the owner-kept trust infrastructure (SKILL.md in both trees, `CODEOWNERS`, `pr-state.sh`'s `trust_critical`), because the `build` job compiles it before it packs the tree that `prove` runs, and because its suites are checks.
types:
- `MitosGate.Imports.Layer.gateTest`
- `MitosGate.SuitesVerify.InventorySpec`
- `MitosGateTest.{SuiteId, Context, CheckStatus, CheckResult, CheckM, Suite}`
- `MitosGateTest.Plan.Options`
- `MitosGateTest.Driver.Config`
statements:
- `MitosGate.Imports.{gate_never_imports_test, gateTest_never_imports_core, gateTest_never_imports_vendor}`
- `MitosGate.SuitesVerify.inventoryFor_eq_some_iff`
- `MitosGateTest.Plan.selectSuites_shard_partition`
- `MitosGateTest.Registry.all_modules_nodup`
reuse: `MitosGate.Lock.{sourceModules, unreached, mem_unreached, unreached_eq_nil_iff}`, `MitosGate.ImportsCli.headerModules`, `MitosGate.IndexMod.{Shard, byMod, byMod_join_perm, flatMap_range_congr, parseCanonNat}`, `MitosGate.SuitesRecord.{renderRecord, logFileName, isPosDecimal, isLowerHex, isSafeField}`, `MitosGate.ContentId.sha256Hex`, `MitosGate.DecideList.sortStrings`, `MitosGate.Util.ciLine`.
library: none. The Imports theorems and `all_modules_nodup` are `decide` facts about this repository's own tables, `inventoryFor_eq_some_iff` unfolds a two-branch definition, and `selectSuites_shard_partition` is `IndexMod.byMod_join_perm` on the filtered list; no pinned library states them. `List.Nodup` and `List.Perm` are `Init`'s.
fixtures: `MitosGateTest.Plan.Fixture` (10 decide theorems), the `#guard`s added to `MitosGate.Imports`, the fixture trees of `Suite.Reachability`, the cases of `Suite.SuitesVerify` and `Suite.Driver`, and the `gate-test` cases of `gate/imports-test.sh`.
threat_model:
- In scope:
  - `MitosGate.Imports.Layer.allowed`: `gate_never_imports_test` (no layer but `gateTest` has a root whose first component is `MitosGateTest`, so no file under `gate/` or `core/` may import the test library), `gateTest_never_imports_core` (no root of `gateTest` starts with `Mitos`), `gateTest_never_imports_vendor` (none is the vendored parser), with `open_on_libraries` and `closed_never_package` unchanged.
  - `MitosGate.SuitesVerify.inventoryFor`: `inventoryFor_eq_some_iff` (`gate-tests` reads `gate/*-test.sh`, `lean-tests` reads `gate-test/MitosGateTest/Suite/*.lean`, nothing else has an inventory). `verdict`, `verifyAccepts` and `verifyAccepts_covers_all_zero_exit` are unchanged and judge the `lean-tests` record as they judge the `gate-tests` ones.
  - `MitosGateTest.Plan.selectSuites`: `selectSuites_shard_partition`.
  - `MitosGateTest.Registry.all`: `all_modules_nodup`. #1102 removed the registry; `MitosGateTest.Discover.select_ok_nodup` states it of discovery.
  - The reachability decision: `Lock.unreached` with `mem_unreached` and `unreached_eq_nil_iff`.
- Out of scope:
  - IO adapters, which cannot get kernel theorems: `SuitesCli.discoverInventory` (filesystem and Git; 18 end-to-end cases in `Suite.SuitesVerify`), `Suite.Reachability.reach` and `findings` (the source-header walk; 13 fixture trees), and the driver `MitosGateTest.Driver` (processes and files; 20 cases in `Suite.Driver`, and `prove` checks the record it writes with `suites verify`).
  - `Plan.parseArgs`: decide fixtures only. A wrong parse can only run fewer suites, which `suites verify` refuses in CI.
  - `Lint.moduleAllowed`'s split of a root into components: the theorems read the first component of each root (`rootHead`); `gate/imports-test.sh` covers the matching (`MitosGateTestX.Suite`, `«MitosGateTest.Suite»`, `MitosGateX.Util`).
  - The strength of a suite's checks when it exits 0: reviewed at PR time.
  - A hung child process: no process-group timeout yet (deferred below); the lane's 30-minute job timeout stops it.
  - External tools: `git`, `sha256sum`, `chmod`, `ln`, Lake, SHA-256 collision resistance.
- Compiled code: `MitosGate.Imports` and `MitosGate.SuitesVerify` are audited roots of `MitosGate.SuitesAudit`, which runs on every `lake build` and refuses `unsafe`, `partial`, hand-written `_unsafe_rec`, `implemented_by`, `extern`, `init`, `builtin_init`, unverified `csimp` and non-standard axioms there. `gate-test/` is test code outside that audit; its `this_module%` elaborator runs at compile time, which is why `gate-test/` is owner-kept like `gate/`.
cut_line: ships the driver, the `Layer.gateTest` firewall, `Suite.Driver`, `Suite.Reachability`, the fixtures barrel, `Suite.SuitesVerify`, the `lean-tests-0` lane with its `prove` verification, and the deletion of `gate/yaml-read-test.sh`.
deferrals:
- The split of `gate/LintTest.lean` into six single-topic suites (`LintAllowlist`, `LintRatchet`, `CiLogSanitize`, `CheatsRunner`, `BaseClosure`, `AcceptRecord`) moves to [#926](https://github.com/kitimark/mitos/issues/926), before #892 retires `mitos-lint-test`. Reason: the PR's size and its two-round budget; the brief allowed it.
- `Workspace.withIsolatedCore`, `Workspace.runLean` and process-group timeouts move to #891, whose isolated `LockMeaning` is their first user.
- Moving the `suites verify` cases of `.github/scripts/gate-tests.test.py` into Lean moves to #892; this row adds the `lean-tests` cases only and leaves the Python cases as they are.
owner_decisions: confirmed in #893 (milestone 14): `record.tsv` from a `lean-tests` job at shard `0/1`, verified in `prove` by `mitos-gate suites verify`. `mitos-ordinary-test` is gone (#916), so #890's line about it is dropped.
lake_findings: Lake v4.36.0 forwards `lake test -- <args>` to the driver verbatim and returns its exit code; it runs the driver from the invoking directory with `LEAN_PATH` set. `needs = ["mitos-gate"]` builds `mitos-gate` before the driver (with no `needs`, a fresh `lake test` leaves `mitos-gate` unbuilt). `lake build` builds only `defaultTargets`. `Package.test` looks the driver up with `String.toName`, which gives the anonymous name for a hyphenated name, so `testDriver = "mitos-test"` fails with "unknown script, executable, or library"; `testDriver = "«mitos-test»"` names the same executable and works.

## Done when
- [x] all `checks` pass locally
- [x] no `sorry`, no new axioms
- [x] each in-scope function of `threat_model` has its characterizing theorem, proved
- [x] run-log record written (ops/runs/)
