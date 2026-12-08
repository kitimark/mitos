# tasks/LT-2b-lint-test-split.md

phase: 2 (Lean test architecture redesign, #893; milestone 14)
goal: `lake test` runs every case of `lake exe mitos-lint-test` in single-topic suites under `gate-test/MitosGateTest/Suite/`, one check per case and none dropped or weakened, and `gate/LintTest.lean` and `mitos-lint-test` are deleted with every line that names them.
statement: none (tooling task)
touches: gate-test/MitosGateTest/Registry.lean, gate-test/MitosGateTest/Suite/LintAllowlist.lean, gate-test/MitosGateTest/Suite/LintRatchet.lean, gate-test/MitosGateTest/Suite/CiLogSanitize.lean, gate-test/MitosGateTest/Suite/CheatsRunner.lean, gate-test/MitosGateTest/Suite/AcceptRecord.lean, eval/cheats/unguarded, eval/cheats/.gitattributes, docs/process.md, gate/LintTest.lean (deleted), gate/MitosGate/CheatsRun.lean (the `runChild` docstring), lakefile.toml, .github/scripts/ci-lane.sh, .github/scripts/ci-lane.test.sh, tasks/LT-2b-lint-test-split.md, ops/runs/
must_not_touch: statements.lock, models.lock, core/, gate/ (but deleting gate/LintTest.lean and the `runChild` docstring), eval/cheats/ (but the comment lines of eval/cheats/unguarded and eval/cheats/.gitattributes), .github/ (but ci-lane.sh and ci-lane.test.sh)
checks: LAKE_NO_CACHE=1 lake build mitos-gate mitos-test +MitosGate.Land.Fifo.Fixtures, lake build, mitos-lint-test built at 8cadb5b (271 cases) as the baseline, lake test (8 suites; the five new ones 273 checks), lake test -- --jobs 4 --shard 0/1 --record-dir DIR then mitos-gate suites verify --prefix lean-tests, the name-by-name comparison of the two outputs, lake exe mitos-gate imports, lake exe mitos-gate runlog, .github/scripts/ci-lane.test.sh, .github/scripts/cheat-shard.test.sh, .claude/scripts/plan-tasks.test.sh, .claude/scripts/pre-pr-check.sh
budget: 10 iterations · 2h wall · 1M tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context
- Wave 2b of the Lean test architecture redesign tracked in [#893](https://github.com/kitimark/mitos/issues/893) and milestone [#14](https://github.com/kitimark/mitos/milestone/14), implementing issue [#926](https://github.com/kitimark/mitos/issues/926), which LT-2 ([#929](https://github.com/kitimark/mitos/pull/929), `tasks/LT-2-lake-test-driver.md`, `deferrals:`) left out.
- #928 (the owner's ruling of 8 Dec that any pinned library may be imported anywhere) removed the Base no-elaborator closure check from `gate/LintTest.lean`, together with the case "import outside the four", and added three "library imports" cases. So `mitos-lint-test` counts 271 cases on `main`, not the 269 of #926, and the sixth suite of #926, `BaseClosure`, has no case left to carry.
- The owner asked on 8 Dec why the PR does not also subtract the old test code. So the deletion that #892 (LT-4) listed moved into this task: `gate/LintTest.lean`, the `mitos-lint-test` executable, its `core` lane step and build target, and the lines that name them.
- Touches owner-kept paths (`gate-test/`, `gate/`, `eval/cheats/`, `.github/`, `lakefile.toml`, `docs/process.md`), so the owner merges.

## Design
depth: build
revisit_when: none
modules:
- `gate-test/MitosGateTest/Suite/LintAllowlist.lean` (~370 lines): the lint cases of models, plugins and core headers, the rule cases, the check that every fixed rule but `import_syntax` has a rule case, and the scoped-token scan. The case lists are `gate/LintTest.lean`'s lines 9 to 262, copied byte for byte.
- `gate-test/MitosGateTest/Suite/LintRatchet.lean` (~170 lines): `unguardedBans` (copied), `cheatGuards`, `unguardedRules`, `ratchet`, the ratchet check and the check that dropping `guards=include_str` is reported.
- `gate-test/MitosGateTest/Suite/CiLogSanitize.lean` (~110 lines): `ciCases` (copied) run on the gate binary that `lake test` built (`Workspace.runGate`), in place of `ciLog`'s own `lake build mitos-gate`.
- `gate-test/MitosGateTest/Suite/CheatsRunner.lean` (~150 lines): the four timeout cases, the three verdict cases and the log write, copied.
- `gate-test/MitosGateTest/Suite/AcceptRecord.lean` (~80 lines): `recordWrite`, copied.
- `gate-test/MitosGateTest/Registry.lean`: the five suites join `all`.
- Each suite reads the repository from `Context.root` in place of the current directory, and records one check per case, named as `mitos-lint-test` prints the case, so the two outputs compare name by name.
- Deleted: `gate/LintTest.lean` (816 lines) and the `[[lean_exe]] mitos-lint-test` entry of `lakefile.toml`. `.github/scripts/ci-lane.sh` drops `mitos-lint-test` from `targets` and the `core` lane's "Model lint allowlist" step, and `ci-lane.test.sh` follows in its inventory, its pinned glue and the two mutations that named them. No other CI step, script or pin names the executable.
- Lines that named them now name the suite that runs the check: the `lake test` row, the gate 1 row, the CI-log and ratchet paragraphs and the gate 1 history line of `docs/process.md` (the "Model lint allowlist" row goes), the headers of `eval/cheats/unguarded` and `eval/cheats/.gitattributes`, the `runChild` docstring, and the module docs of the five suites. One `unguardedBans` list is left, `LintRatchet`'s.
types: none new; each suite is a `MitosGateTest.Suite`.
statements:
- `MitosGateTest.Suite.LintRatchet.mem_appendMissingIncludeStr`
- `MitosGateTest.Suite.LintRatchet.appendMissingIncludeStr_of_absent`
- `MitosGateTest.Suite.LintRatchet.ratchet_reports_missing_includeStr`
reuse: the case data and checks of `gate/LintTest.lean`; `MitosGate.Lint.{syntaxEnv, check, checkModel, Rule, banned}`, `MitosGate.ImportsCli.checkSource`, `MitosGate.Imports.Layer`, `MitosGate.CheatsRun.{inRunDir, runChild, runJob, copyTree}`, `MitosGate.Cheats.Verdict`, `MitosGate.Accept.writeByRename`, `MitosGate.Excerpt.ofLog`, `MitosGate.{startsCommand, copyFile}`, `MitosGateTest.Workspace.{runGate, runProc}`.
library: `LintRatchet` uses `Init`'s `List.all`, `List.all_eq_true` and `bne_iff_ne` in place of the hand-written `lacksIncludeStr` and `lacksIncludeStr_iff` of the deleted `gate/LintTest.lean`. The other suites add no definition or lemma that a pinned library states: their helpers read this repository's files, run processes, or are the copied case lists.
fixtures: the 273 checks of the five suites, which are the 271 cases of `mitos-lint-test` and the two checks it runs but leaves out of its count.
threat_model:
- In scope:
  - The move itself: each case of `mitos-lint-test` has one check in one suite that fails when the case fails, and no case is dropped, relaxed or changed. Checked by copying the case lists and check bodies by line range, and by comparing the two outputs name by name (271 to 271, plus the two uncounted checks).
  - `LintRatchet.appendMissingIncludeStr`: `mem_appendMissingIncludeStr` (it adds `includeStrGuardError`, exactly when no guard names `include_str`), with `appendMissingIncludeStr_of_absent` and `ratchet_reports_missing_includeStr` carried over.
  - The one `unguardedBans` list, `LintRatchet`'s, must equal `eval/cheats/unguarded`.
  - The retirement (added with the owner's ask of 8 Dec, before any review of it): no check is lost. Every case that `mitos-lint-test` ran at 8cadb5b has a check of the same name in `lake test`, and no CI step, script or pin but the `core` lane step and the build target ran or named the executable.
- Out of scope:
  - The strength of the cases themselves: they are `main`'s, unchanged.
  - `ratchet`, `cheatGuards`, `unguardedRules` and the IO checks of the other suites: copies of `gate/LintTest.lean`'s IO code, which no kernel theorem can state; they run on the real tree and corpus in CI.
  - The Base no-elaborator closure check: #928 removed it under the owner's ruling, so no suite brings it back.
  - Running the suites in parallel threads of one process (`--jobs 4`): only `LintAllowlist` loads an environment, and `CheatsRunner`'s process scan is keyed by its own pid.
  - External tools: `bash`, `setsid`, `unshare`, `ln`, Git, Lake.
- Compiled code: `gate-test/` is test code outside `MitosGate.SuitesAudit`; this PR adds no `implemented_by`, `extern`, `init`, `csimp`, `partial` or `unsafe`, and no metaprogram.
cut_line: ships the five suites, their registration, and the deletion of `gate/LintTest.lean` and `mitos-lint-test` with every line outside `tasks/`, `ops/runs/` and `plan/` that names them. Task files and plan rows of finished tasks are records and keep their names.
deferrals:
- From #926: the `BaseClosure` suite. #928 removed its only case, the Base no-elaborator closure check, under the owner's ruling of 8 Dec, so there is nothing to split out.
owner_decisions: confirmed in #893 (milestone 14), and waves 3 and 4 of the milestone plan, which start with #926, approved by the owner on 8 Dec 2026. The ruling of #928 (8 Dec) settles `BaseClosure`. The owner's ask of 8 Dec moves the deletion of `gate/LintTest.lean` and `mitos-lint-test` here from #892.

## Done when
- [x] all `checks` pass locally
- [x] `gate/LintTest.lean` and `mitos-lint-test` deleted; no line outside `tasks/`, `ops/runs/` and `plan/` names them
- [x] no `sorry`, no new axioms
- [x] each in-scope function of `threat_model` has its characterizing theorem, proved
- [x] run-log record written (ops/runs/)
