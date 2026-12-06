# tasks/LT-1-proved-suite-admission.md

phase: 2 (Lean test architecture redesign, #893; milestone 14)
goal: Replace the untrusted Python `gate-tests.py verify` checker with a kernel-proved, compiled-code-audited `mitos-gate suites verify` subcommand backed by a shared generic `ShardAggregate` engine and canonical `record.tsv` wire format, wired into `prove` in `.github/workflows/ci.yml` with lockstep tests.
statement: none (tooling task)
touches: gate/MitosGate/DecideList.lean, gate/MitosGate/IndexMod.lean, gate/MitosGate/CheatsShard.lean, gate/MitosGate/CheatsRecord.lean, gate/MitosGate/CheatsSlot.lean, gate/MitosGate/CheatsAggregate.lean, gate/MitosGate/CheatsRun.lean, gate/MitosGate/ShardAggregate.lean, gate/MitosGate/SuitesRecord.lean, gate/MitosGate/SuitesVerify.lean, gate/MitosGate/SuitesAudit.lean, gate/MitosGate/SuitesCli.lean, gate/Main.lean, .github/scripts/gate-tests.py, .github/workflows/ci.yml, .github/scripts/cheat-shard.test.sh, .github/scripts/gate-tests.test.py, tasks/LT-1-proved-suite-admission.md, ops/runs/
must_not_touch: statements.lock, models.lock, core/, eval/cheats/, gate/MitosGate/Base/Text.lean, gate/MitosGate/Workflow/
checks: LAKE_NO_CACHE=1 lake build, ldd .lake/build/bin/mitos-gate (no not found or /.elan/), lake exe mitos-gate imports, lake exe mitos-gate lock --check, lake exe mitos-gate runlog, .claude/scripts/plan-tasks.test.sh, .github/scripts/cheat-shard.test.sh, python3 -I .github/scripts/gate-tests.test.py, bash gate/cheats-shard-test.sh, bash gate/workflow-pins-test.sh, bash gate/workflow-test.sh, bash gate/lake-no-cache-test.sh, bash gate/cache-logs-test.sh, lake exe mitos-lint-test, cd core && LAKE_NO_CACHE=1 lake check
budget: 20 iterations · 2h wall · 1M tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context
- Wave 1 (LT-1) of the 4-wave Lean test architecture redesign tracked in [#893](https://github.com/kitimark/mitos/issues/893) and Milestone [#14](https://github.com/kitimark/mitos/milestone/14), implementing issue [#889](https://github.com/kitimark/mitos/issues/889).
- Touches owner-kept trust-critical paths (`gate/`, `.github/`), so owner review and merge apply.

## Design
depth: build
revisit_when: none
modules:
- `gate/MitosGate/DecideList.lean` (+~50 lines): prove `firstDup_none_iff_nodup` beside `firstDup`.
- `gate/MitosGate/IndexMod.lean` (+~180 lines): lift `Shard`, `Conclusion`, `firstEmpty`, `parseCanonNat`, `byMod_map`, `split_*` lemmas, proofs, and fixtures.
- `gate/MitosGate/CheatsShard.lean`, `CheatsRecord.lean`, `CheatsSlot.lean`, `CheatsAggregate.lean`, `CheatsRun.lean`: re-export shared algebra from `IndexMod`, preserve `RunRefusal.text`, refactor `CheatsAggregate.verdict` onto `ShardAggregate.verify` while preserving `AggregateAccepts`, `CorpusReject.jobs`, `MergePlan`, and all 17 `CheatsFixture` theorems.
- `gate/MitosGate/ShardAggregate.lean` (~290 lines, copies `CheatsAggregate.lean` layout): generic proved fail-closed shard aggregator (`ShardPolicy`, `JobStatus`, `verify`, `verify_eq_accept_iff`, `verify_accept_iff`, `Fixture`).
- `gate/MitosGate/SuitesRecord.lean` (~450 lines, copies `Base/Text.lean` + `CheatsRecord.lean` layout): canonical LF-terminated `record.tsv` codec (`renderRecord`, `parseRecord`, `parseRecord_version_one`, `parseRecord_render`, `Fixture`).
- `gate/MitosGate/SuitesVerify.lean` (~590 lines, copies `CheatsSlot.lean` + `CheatsAggregate.lean` layout): fail-closed suite admission (`ShardSlot`, `SuiteSlotFault`, `VerifyInput`, `rowsMatch`, `checkSlot`, `verdict`, `rowsMatch_none_iff`, `checkSlot_ok_iff`, `verifyAccepts`, `verifyAccepts_covers_all_zero_exit`, `Fixture`).
- `gate/MitosGate/SuitesAudit.lean` (~120 lines, copies `Watch.lean` + `Yaml.lean` audit layout): compile-time axiom and compiled-code audit over pure admission modules, imported by `SuitesCli.lean`.
- `gate/MitosGate/SuitesCli.lean` (~260 lines, copies `CheatsRun.lean` layout) and `gate/Main.lean`: thin OS/Git adapter for `mitos-gate suites verify`.
- `.github/scripts/gate-tests.py`, `.github/workflows/ci.yml`, `.github/scripts/cheat-shard.test.sh`, `.github/scripts/gate-tests.test.py`: emit canonical `record.tsv`, refuse empty shards, delete `gate-tests.py verify`, add `Verify gate test shards (mitos-gate suites verify)` step before `cheats aggregate`, add `retention-days: 7` on `gate-tests-*`, and preserve all mutation test coverage.
types:
- `MitosGate.IndexMod.{Shard, Conclusion}`
- `MitosGate.ShardAggregate.{JobStatus, ShardPolicy, AggregateInput, AggregateReject, ShardVerdict}`
- `MitosGate.SuitesRecord.{Sha40, Sha256Hex, RunId, CheckoutIdentity, SuiteEntry, RecordedRow, ShardRecord, RecordParseError}`
- `MitosGate.SuitesVerify.{ShardSlot, SuiteSlotFault, VerifyInput, VerifyVerdict}`
statements:
- `MitosGate.DecideList.firstDup_none_iff_nodup`
- `MitosGate.IndexMod.{byMod_map, Shard.mk?_eq_some_iff, Shard.parse_render, firstEmpty_none_iff}`
- `MitosGate.ShardAggregate.{verify_eq_accept_iff, verify_accept_iff}`
- `MitosGate.CheatsAggregate.aggregateAccepts`
- `MitosGate.SuitesRecord.{parseRecord_version_one, parseRecord_render}`
- `MitosGate.SuitesVerify.{rowsMatch_none_iff, checkSlot_ok_iff, verifyAccepts, verifyAccepts_covers_all_zero_exit}`
reuse: `MitosGate.Base.Text`, `MitosGate.DecideList`, `MitosGate.IndexMod`, `MitosGate.CtorIdx`, `MitosGate.ContentId.sha256Hex`, `MitosGate.CheatsRun.withoutTrailingSep`, `MitosGate.Util.ciLine`.
library: none (Layer.gate is closed to Mathlib and Batteries in gate/MitosGate/Imports.lean)
fixtures: `MitosGate.IndexMod.Fixture`, `MitosGate.ShardAggregate.Fixture`, `MitosGate.SuitesRecord.Fixture`, `MitosGate.SuitesVerify.Fixture`, `MitosGate.CheatsAggregate.Fixture`, plus CLI parse theorems in `MitosGate.SuitesCli`.
threat_model:
- In scope:
  - `MitosGate.DecideList.firstDup`: `firstDup_none_iff_nodup`
  - `MitosGate.IndexMod.{Shard.mk?, Shard.parse, Shard.render, firstEmpty, byMod}`: `Shard.mk?_eq_some_iff`, `Shard.parse_render`, `firstEmpty_none_iff`, `byMod_map`, `byMod_join_perm`, `byMod_disjoint`
  - `MitosGate.ShardAggregate.verify`: `verify_eq_accept_iff`, `verify_accept_iff`
  - `MitosGate.CheatsAggregate.verdict`, `CheatsSlot.checkSlot`: `checkSlot_ok_iff`, `aggregateAccepts`
  - `MitosGate.SuitesRecord.{parseRecord, renderRecord}`: `parseRecord_version_one`, `parseRecord_render`
  - `MitosGate.SuitesVerify.{rowsMatch, checkSlot, verdict}`: `rowsMatch_none_iff`, `checkSlot_ok_iff`, `verifyAccepts`, `verifyAccepts_covers_all_zero_exit`
- Out of scope:
  - OS, Git, and filesystem boundary adapters (`SuitesCli.cli`, `Main.main`): side-effecting `IO` cannot receive kernel `iff` theorems; kept thin and covered by `.github/scripts/gate-tests.test.py`.
  - `.github/scripts/gate-tests.py run`: untrusted shard producer; any omitted suite, tampered script, extra/symlinked file, or non-zero exit is refused fail-closed by `mitos-gate suites verify`.
  - External OS tools and cryptographic assumptions: `git`, `sha256sum`, `test`, Python/Bash runtimes, SHA-256 collision resistance.
  - Strength of individual suite test assertions while exiting 0: reviewed at PR time, not proved by shard accounting.
- Compiled code: in scope for all pure admission modules (`Base.Text`, `DecideList`, `IndexMod`, `ShardAggregate`, `SuitesRecord`, `SuitesVerify`, `Imports`). `MitosGate.SuitesAudit` runs on every `lake build` and refuses `unsafe`, `partial`, hand-written `_unsafe_rec`, `implemented_by` (except compiler-generated `ctorIdx` verified by `MitosGate.CtorIdx.generatedCtorIdxImpl`), `extern`, `init`, `builtin_init`, unverified `csimp` overrides, non-standard axioms (only `propext`, `Classical.choice`, `Quot.sound`), and non-trusted `@f = @g` equality swaps using non-standard axioms. Pure admission modules do not import `Lean`, so metaprograms editing the environment are excluded from the pure closure.
cut_line: Wave 1 ships shared shard algebra, generic `ShardAggregate` + `CheatsAggregate` refactor, canonical `record.tsv` codec, proved `SuitesVerify`, compile-time `SuitesAudit`, `mitos-gate suites verify` CLI, CI `prove` integration, and deletion of `gate-tests.py verify`.
deferrals: `lake test` driver (`MitosGateTest` / `mitos-test`), `Layer.gateTest` import firewall, `lean-tests` CI job, and absorption of Tier-1 shell/Lean wrappers defer to Waves 2–4 (#890, #891, #892).
owner_decisions: confirmed in #893 (Milestone #14) to use canonical `record.tsv`, verify shards fail-closed in `prove`, and remove `gate-tests.py verify`.

## Done when
- [x] all `checks` pass locally
- [x] no `sorry`, no new axioms
- [x] each in-scope function of `threat_model` has its characterizing theorem, proved
- [x] run-log record written (ops/runs/)
