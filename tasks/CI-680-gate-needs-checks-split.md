# CI-680: gate waits with needs, and checks runs in two halves

phase: n/a (CI and toolchain milestone; issues #680 and #681)
goal: `gate` starts only after `prove` and holds no runner while the corpus runs, and the steps of `checks` run in two parallel jobs, with every check kept and every fail-closed path still red
statement: none (tooling task)
touches: .github/workflows/ci.yml, .github/scripts/ci-trust.sh, .github/scripts/ci-trust.test.sh, .github/scripts/cheat-shard.test.sh, .github/scripts/gate-tests.test.py, .github/scripts/cache-key.test.sh, gate/cache-logs-test.sh, gate/cache-logs-mutations.py, gate/lake-no-cache-check.py, .claude/skills/kitimark-mode/SKILL.md and .agents/skills/kitimark-mode/SKILL.md (PR owner step 4), .agents/scripts/agents-roster.tsv (its stamp), .claude/scripts/land.sh and .claude/scripts/land.test.sh (a failed `gate` in a cancelled run), the land.sh rows of .claude/README.md and docs/process.md, this task, its run log
must_not_touch: statements.lock, models.lock, core/, eval/, gate/MitosGate/, gate/MitosGate/Snapshot/Fixtures.lean, gate/MitosGate/Snapshot/Obs.lean, gate/snapshot-test.sh, the cheat-shard matrix, phase plans
checks: ci-trust, cheat-shard, gate-tests protocol and workflow mutations, cache-key, native cache-log controls and mutations, LAKE_NO_CACHE pins and mutations, workflow pins and their mutations, native/PyYAML workflow comparison, land.sh cases and mutants, agents roster, runlog, shellcheck, actionlint, current-head hosted CI
budget: 20 iterations · 4h wall · 1.5M tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

[#680](https://github.com/kitimark/mitos/issues/680) and [#681](https://github.com/kitimark/mitos/issues/681)
state the measured base, over the 653 `ci` runs of 2026-11-15 to 2026-11-28: `gate` held a runner
for a median of 11.5 min per run, and `checks` was the last job to finish in 109 of 117 successful
full runs, at a median of 9.4 min on a cache hit. The data is the researcher's CSV export of the
REST jobs and steps routes.

## Design

depth: build: the workflow, the script and their tests, checked against the real step scripts
revisit_when: the CI job graph, the cache producer or gate's label rule change

modules:

| File | Topic |
| --- | --- |
| `.github/workflows/ci.yml` | `checks` keeps the script, rule, workflow and land checks, the gate binary upload, the core spec checks and the model lint test; `checks-eval` runs the example workspace build, the go.mod differential runner, mutant prepare, the scorecard and plugin acceptance; `prove` needs both; `gate` needs `prove` with `if: always()` |
| `.github/scripts/ci-trust.sh` | `aggregate` reads `PROVE` on an event that runs `prove`, then the labels; on a label event it requires `PROVE=skipped` and keeps the bounded lookup of the earlier run |
| `.github/scripts/ci-trust.test.sh` | each fail-closed `PROVE` value on every content event, the label read after `prove`, the label path, and the `PROVE` wiring |
| `.github/scripts/cheat-shard.test.sh`, `.github/scripts/gate-tests.test.py` | the exact job graph: `gate` needs exactly `prove` and runs `always()`, no gate step is conditional, `prove` needs both halves and refuses a `checks-eval` that did not succeed, before the native aggregate |
| `.github/scripts/cache-key.test.sh`, `gate/cache-logs-*`, `gate/lake-no-cache-check.py` | the new restore block, its log cleanup and its `LAKE_NO_CACHE` |
| `.claude/scripts/land.sh`, `.claude/scripts/land.test.sh` | a failed `gate` whose run was cancelled is re-run as a cancelled one (added after the first push, a deviation from the first map) |

types: `PROVE` is `${{ needs.prove.result }}`. `CHECKS_EVAL` is `${{ needs.checks-eval.result }}`.
statements: `gate` runs on every path. Any `PROVE` other than `success` fails `gate` on a push or a pull-request event that runs `prove`. A label event's `PROVE` must be `skipped`. `prove` fails unless both halves, every gate suite shard and every cheat shard succeeded.

Choices and reasons:

- The cut. Split by the median step times of the 98 successful cache-hit `checks` jobs since
  2026-11-21 19:30 UTC (one export, no reruns). With the model lint test in `checks`, the
  estimate is `checks` 289 s (p90 353) and `checks-eval` 306 s (p90 384); with it in
  `checks-eval`, 274 s and 318 s (p90 408). The lint test is a gate unit test that needs only
  the root build, so it stays in `checks`.
- The cache. `checks` keeps the only save, on a push to `main`. Its `lake check` builds core's
  default targets into `core/.lake`, `Mitos.Impl` and `Mitos.Proofs` included (a local run
  left both there; the root `lake build` builds neither). The example and eval builds it saves
  are the ones it restored. On the 19 measured
  rebuild runs the example workspace step took a median of 1 s and the scorecard 4 s, so
  `checks-eval` rebuilds what changed in seconds.
- `checks-eval`'s result. The native aggregate takes one `--checks` result and pins it in its
  theorem and record, so the prove step refuses a `checks-eval` other than `success` in shell,
  before the gate suite verification and the aggregate. `gate-tests.test.py` runs the real step
  with each status.
- The label path keeps today's order: labels, the bounded wait for the earlier run, labels again.
  On a content event `gate` starts after `prove`, so one labels read there is already after the
  corpus.
- Cancellation. `always()` runs `gate` on a cancelled run, so a run cancelled before `gate`
  starts ends with a red `gate` whose log says `prove` concluded `cancelled` or failed on a
  cancelled job, not with a cancelled `gate`. PR owner step 4 now names that case.
- `land.sh`. Before this change a run cancelled at the head ended with a cancelled `gate`, and
  `land.sh` re-ran its failed jobs; after it, the same run ends with a failed `gate`, which
  `mitos-gate land` stops on as `stuck red`. So `land.sh` reads a failed `gate` whose run
  concluded `cancelled` as cancelled before it asks `mitos-gate land`, and the existing re-run
  rule (run over, attempt below 3) then applies unchanged. A green `gate` keeps its state, and a
  failed one in a run that failed, or whose run cannot be read, stays red. `mitos-gate land` and
  the snapshot are unchanged.
- Pins. The three action references that `checks-eval` copies from `checks` are pinned to the
  commits their `v4` tags name today (`actions/checkout` v4.4.0, `actions/cache` v4.3.0), the
  same pins `land.yml` uses, so the job runs the same code. The rest of `ci.yml` stays for #167.

## Done when
- [x] all `checks` pass locally
- [x] no `sorry`, no new axioms
- [x] run-log record written (ops/runs/)
