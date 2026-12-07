# tasks/899-retire-pyyaml-differential.md

phase: gate architecture
goal: CI and the gate suites read every workflow only through `mitos-gate workflow leaves` (the vendored L4YAML parser), and nothing installs or imports PyYAML, while every check that is not a comparison with PyYAML keeps what it rejects.
statement: none (tooling task)
touches: .github/workflows/ci.yml, .github/scripts/cache-key.test.sh, .github/scripts/gate-tests.test.py, .github/scripts/land-command/test_land.py, gate/workflow_tree.py (new), gate/workflow-check.py, gate/workflow-differential.py, gate/workflow-resource-benchmark.py, gate/lake-no-cache-check.py, gate/lake-no-cache-test.sh, gate/land-command-test.sh, deleted gate/workflow-diff.sh, gate/workflow_leaves.py and gate/workflow-diff-test.sh, tasks/755-yaml-audit-gaps.md (its `checks:` line), tasks/P3-008-oracles.md (one deferral line), this file, ops/runs/2026-12-07/899-retire-pyyaml-differential-pr-owner-1.json and ...-pr-owner-2.json
must_not_touch: core/, eval/ (the `eval/oracle/` PyYAML oracle for GhaUses stays, P3-008), statements.lock, models.lock, the lockfiles and toolchain, plan/, gate/MitosGate/, gate/vendor/
checks: lake build, imports, lock, runlog, gate/workflow-test.sh, gate/lake-no-cache-test.sh, gate/land-command-test.sh, gate/workflow-pins-test.sh, gate/workflow-select-test.sh, gate/cache-logs-test.sh, gate-tests.test.py, cache-key.test.sh, cheat-shard.test.sh, ci-trust.test.sh, cache-logs.test.sh, cancel-superseded.test.sh, nightly-baseline.test.sh, plan-tasks.test.sh, gate/workflow-differential.py, gate/workflow-resource-benchmark.py, shellcheck, actionlint, pre-pr-check
budget: 10 iterations · 4h wall · tokens not metered
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

[#899](https://github.com/kitimark/mitos/issues/899): the owner asked to retire the PyYAML
differential that [#361](https://github.com/kitimark/mitos/issues/361) added and to trust the
vendored L4YAML parser (`gate/vendor/l4yaml`, read by `gate/MitosGate/Yaml.lean`) alone, to cut
code and CI complexity. [#450](https://github.com/kitimark/mitos/issues/450) holds the minors on
the PyYAML side of that comparison, which this change makes moot. #405, #413 and #755 track the
reader and the vendor audit, which this change leaves alone.

## Design

depth: build
revisit_when: none
modules: `gate/workflow_tree.py` (about 60 lines) owns one thing: run `mitos-gate workflow leaves`
  on a file and rebuild the mapping from its leaves, refusing a file the reader refuses and a leaf
  list that is not one document's leaves. Every ported check imports it instead of `yaml`. Each
  check keeps its own logic unchanged.
types: `load(file, gate) -> dict` raises `Refused` when the reader exits non-zero or writes to
  stderr; `tree(leaves) -> dict` raises `ValueError` on a repeated path, a gap in a sequence, a
  path that crosses a scalar or another kind of node, a path that extends an empty collection, a
  value that is neither text nor an empty collection, and a root that is not a mapping. Every
  scalar is text, as in the reader's leaves. `workflow-differential.py` and
  `workflow-resource-benchmark.py` pass every accepted output through `tree`.
statements: none. No Lean changes.
reuse: the `leaves` verb of `gate/MitosGate/WorkflowCli.lean` and its fixture driver
  `gate/workflow-check.py`, which already pin its output on every fixture.
library: none, no Lean file is touched.
fixtures: the existing workflow fixtures, now also rebuilt into trees. In `workflow-check.py`: 17
  malformed leaf lists; two stub readers (one writes to stderr, one exits 3) after a real read of
  the same bytes; a stub that prints a root scalar, which `workflow-differential.py` and
  `workflow-resource-benchmark.py --family plain-scalar` must refuse; a sandbox whose only
  workflow is `.yaml`. One reader-refusal mutation in `lake-no-cache-check.py`. In
  `cache-key.test.sh`: `expect_refusal` for the nine fixtures the reader refuses, and a copy of
  the script in a checkout with no gate binary.
threat_model: In scope: (1) each check that read YAML with PyYAML reads the same file through
  `mitos-gate workflow leaves` and fails when the reader refuses the file; (2) `workflow_tree`
  rebuilds exactly the mapping whose leaves it gets, and refuses the malformed leaf lists and the
  stub readers above; (3) no check, fixture or mutation that is not a comparison with PyYAML is
  removed or stops rejecting its input; (4) no CI step or gate suite needs PyYAML; (5) a check
  that now needs the gate binary runs after `lake build` or builds it first, and fails when the
  binary is missing; none is skipped. Out of scope: agreement between L4YAML and any other parser,
  GitHub's YamlDotNet included (the owner's ruling in #899); the reader's own subset and
  refusals, unchanged here (#405, #413, #755); the `eval/oracle/` PyYAML oracle (P3-008); a Lean
  port of the Python checks.
cut_line: retire the comparison and its tooling, port the readers, keep every other check.
deferrals: the minor findings of the pre-PR review are in #900.
owner_decisions: the owner merges (trust infrastructure). No spec path.

## Inventory

Each removed or changed file and step, whether it was only a comparison with PyYAML, and where
its other protection went.

| Item | Only a PyYAML comparison? | Protection kept, and where |
|---|---|---|
| `ci.yml` `checks`: "Make PyYAML available for the independent workflow parser" | yes (installs the second parser) | none needed |
| `ci.yml` `checks`: "Compare every workflow with PyYAML" (`gate/workflow-diff.sh`) | yes. Its only other effect was that each workflow must be read by the reader without a panic | `mitos-gate workflow pins` refuses any workflow the reader refuses (`workflow-pins-test.sh`, 284 checks), and `workflow-check.py` now reads every workflow and the setup action with both verbs |
| `ci.yml` `gate-tests`: the `python3-yaml` install line | yes | the step keeps installing ShellCheck |
| `gate/workflow-diff.sh`, `gate/workflow_leaves.py` | yes, the comparison tool. Its exit 2 on a missing PyYAML, its `::` escaping and its subset checks exist only for the comparison | deleted |
| `gate/workflow-diff-test.sh` | yes, the tool's self-test, except its `two.yaml` case: the workflow list includes `.yaml` files | deleted with the tool; `workflow-check.py` now finds workflows with `workflows(root)` and a sandbox whose only workflow is `.yaml` pins it |
| `gate/workflow-differential.py` (manual qualification, never in CI) | the leaf equality with PyYAML, yes; the rest, no | kept in place without PyYAML: 700 seeded mutants, no `PANIC`, exit 0 or 1, a refusal has empty stdout and a diagnostic, an accepted input has no stderr and its leaves rebuild into one tree (pinned by a stub that prints a root scalar), the seven live bases are accepted. Same counts as `main`: 250 accepted, 450 refused |
| `gate/workflow-check.py` (`workflow-test.sh`) | only its last loop, which compared seven live workflows with PyYAML | every fixture, structure, line-work and CLI case is unchanged. The live loop now covers every workflow plus `.github/actions/setup/action.yml`: both verbs exit 0 with no output, and the leaves rebuild into a tree that flattens back to them. New: the tree round trip on every accepted case, `Refused` on every refused case, the fixtures listed under Design |
| `gate/workflow-resource-benchmark.py` (manual, never in CI) | only the PyYAML oracle for status-0 workloads without a written expectation | exit status, exact diagnostics, the written leaf expectations, and the frontier limits (2 s CPU, 256 MiB RSS) are unchanged. Every accepted output now rebuilds into one tree (pinned like the mutant script) |
| `gate/lake-no-cache-check.py` (`lake-no-cache-test.sh`) | no: a workflow property, with PyYAML as its reader | ported to `workflow_tree`; a refused workflow is a problem. All 41 mutations still rejected, plus a new reader-refusal mutation (42); 11 Lake jobs pinned. The suite now builds `mitos-gate` first, as `workflow-pins-test.sh` does |
| `.github/scripts/cache-key.test.sh` | no: setup-action save, cleanup, cache path and restore-keys rules, with PyYAML as reader | ported; the step moves after `lake build` in `checks`, and the script fails when `.lake/build/bin/mitos-gate` is missing (pinned by a copy run in a checkout without it). Nine fixtures spell a key outside the reader's subset; they are still rejected, now by the reader, with the `reader-refusal:` prefix and the exact reason required (see Choices) |
| `.github/scripts/gate-tests.test.py` | no: `ci.yml` composition | ported; only its YAML reads changed, and `fail-fast`, `shard` and `retention-days` are expected as text |
| `.github/scripts/land-command/test_land.py` (`land-command-test.sh`) | no: `land-command.yml` shape | ported; it read with `BaseLoader` (all text) before, so no expectation changed. The suite now builds `mitos-gate` first |
| `docs/process.md` | n/a | names none of the removed files or steps (#450's item 8 notes the comparison never got a matrix row), so no line changes |
| `tasks/755-yaml-audit-gaps.md` | n/a | its open task's `checks:` line drops `workflow-diff-test`. Task files of merged work keep their history |
| `tasks/P3-008-oracles.md` | n/a | its deferral said the nightly installs PyYAML "as `ci.yml` does today"; it now says `ci.yml` did until #899. Its design lines that name `gate/workflow_leaves.py` stay as history. The two `plan/phase-3.md` lines this makes stale are the owner's, in #900 |

## Choices

- **Python reader, not a Lean port.** The checks stay in Python and swap only their reader, so
  each check's logic and mutations are byte-for-byte what they were, and the change can be judged
  check by check. Rewriting the regular expressions of `lake-no-cache-check.py` in Lean would
  change the checks themselves; that belongs in its own task.
- **One shared reader.** Four consumers need the same rebuild, so it lives once in
  `gate/workflow_tree.py`, next to the fixture driver that pins it. The consumers under
  `.github/scripts/` append `gate/` to `sys.path` (after their own folder), so the many `gate/*.py`
  modules cannot shadow theirs. Each consumer except `test_land.py`, which runs under `-B`, sets
  `sys.dont_write_bytecode` before the import, so a run leaves no `gate/__pycache__` in the
  checkout.
- **The gate binary comes first.** `cache-key.test.sh` moves after `lake build` in `checks` on
  purpose, since it now reads through the built gate; it fails when the binary is missing.
  `gate-tests.test.py` already ran after the build. `lake-no-cache-test.sh` and
  `land-command-test.sh` now run `lake build mitos-gate` first, as `workflow-pins-test.sh` does;
  in CI their job has built it already. No check is skipped.
- **Text, not PyYAML types.** The reader's leaves are text. GitHub passes env values and action
  inputs as strings, so `LAKE_NO_CACHE: 1` and `save: false` now read as `"1"` and `"false"`, as
  the runner sees them. PyYAML read them as an integer and a boolean, which the old checks counted
  as wrong. No mutation or fixture used either spelling.
- **Reader refusals in `cache-key.test.sh`.** The reader refuses a quoted key (`non-plain key`)
  and an explicit key (`complex or explicit key`), and `gate/workflow-fixtures/cases.json` pins
  both refusals (`key-style`, `complex-key`). So the fixtures `elan-qkey-{1,2}`,
  `elan-skey-{1,2}`, `elan-qtitle-{1,2}` (quoted `restore-keys`), `elan-explicit-{1,2}` and
  `lake-prefix-elan-qname` now go through `expect_refusal`, which requires the `reader-refusal: `
  prefix and the exact reason at the end, instead of `restore-keys` or `lake-count`. The nine
  expects are changed, not removed, and each input is still rejected. The rule's own handling of
  quoted and explicit `restore-keys` keys is now unreachable, because the reader refuses those
  spellings first. With the old needle, `elan-qkey` and `elan-skey` would pass only because the
  refusal's path text holds `restore-keys`. The plain spellings (`restore-keys : `,
  `Restore-Keys`, `RESTORE-KEYS`, `Actions/Cache`, folded key) still reach the rule and still fail
  with its own reason, so the rule's case-insensitive matching stays pinned.
- **`workflow-differential.py` keeps its name.** Its robustness checks are not a comparison, so
  they stay (when unsure, keep). Renaming the file would leave its name stale in the task records
  that ran it.
- **The cgroup fields of the resource benchmark.** On this host `/sys/fs/cgroup/cpu.max` does not
  exist (cgroup v1), so the benchmark stops after qualification, on `main` as on this branch. The
  measured run below used a scratch copy that differs only in those two report fields.

## Verification

All on head `9894c7c` plus this change, Lean v4.36.0, with a `python3` on `PATH` that cannot
import PyYAML (`python3 -S` wrapper; `import yaml` fails).

- `lake build mitos-gate`: built (the first parallel build lost `ProtectionPins` to the OOM
  killer, exit 137; the rerun completed, 1461 jobs).
- `gate/workflow-test.sh`: 148 fixtures, 35 structure cases, 37 line-work cases, nine live files
  (eight workflows and the setup action), placement 52 mutations; 31 s (main's version: 19 s).
- `gate/lake-no-cache-test.sh`: 11 Lake jobs pinned, 42 mutations rejected (main: 41); 4 s.
- `gate/land-command-test.sh`: 42 tests OK.
- `python3 -I .github/scripts/gate-tests.test.py`: 14 tests OK.
- `.github/scripts/cache-key.test.sh`: 4 blocks, 13 lake files, 7 elan files; every fixture
  rejected with its expected reason.
- `python3 -I gate/workflow-differential.py`: 700 mutants, 250 accepted, 450 refused, the same
  counts as `main`'s PyYAML version on the same binary.
- `gate/workflow-resource-benchmark.py` (scratch copy, see Choices), 5 runs: 90 families
  qualified, 0 failures; the 61 frontier families peak at 0.28 s CPU and 173,404 KiB RSS, under
  the 2 s and 262,144 KiB limits.
- A last comparison with PyYAML 6.0.1 (`main`'s `workflow_leaves.py --diff` on this head's eight
  workflows and the setup action): 9 files compared, 0 differences.
- `workflow-pins-test.sh` 284 checks, `workflow-select-test.sh`, `gate/cache-logs-test.sh`,
  `cheat-shard.test.sh`, `ci-trust.test.sh`, `cache-logs.test.sh`, `cancel-superseded.test.sh`,
  `nightly-baseline.test.sh`, `plan-tasks.test.sh`, `mitos-gate imports`, `mitos-gate lock
  --check`: pass.
- shellcheck 0.11.0 `-S warning` on the edited shell scripts: clean. actionlint 1.7.12 on
  `ci.yml`: clean (it reports `queue:` in `land-command.yml` and `record.yml`, unchanged here).

## Done when
- [x] all `checks` pass locally
- [x] no `sorry`, no new axioms (no Lean change)
- [x] each in-scope item of `threat_model` has its check: the ported checks fail on a reader
  refusal, the tree round trip, the malformed lists and the stub readers pin `workflow_tree`, and
  the inventory above maps each kept protection
- [x] run-log record written (ops/runs/)
