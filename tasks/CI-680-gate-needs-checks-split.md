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
| `.claude/scripts/land.sh`, `.claude/scripts/land.test.sh` | a `gate` that failed or was cancelled is read from its run before `mitos-gate land`: pending, cancelled (and re-run) or red (added after the first push, a deviation from the first map) |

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
  cancelled job, not with a cancelled `gate`. PR owner step 4 now names that case, and says it
  is red when a job of the run timed out, since a timed-out job also concludes `cancelled`.
- `land.sh`. Before this change a run cancelled at the head ended with a cancelled `gate`, and
  `land.sh` re-ran its failed jobs; after it, the same run ends with a failed `gate`, which
  `mitos-gate land` stops on as `stuck red`. Round 1 read a failed `gate` whose run concluded
  `cancelled` as cancelled. Its verdict found two faults with one cause: GitHub creates a job's
  check run only once the jobs it needs are done, so the newest `gate` check no longer stands
  for the newest attempt of its run. A re-run's `gate` appears only when `prove` ends, and until
  then the newest `gate` is the earlier attempt's failure; and a run whose job timed out also
  concludes `cancelled`. So round 2 reads every `gate` that failed or was cancelled from the run
  of the newest `gate` check at the head (`read_gate`), before it asks `mitos-gate land`:
  - the run is not over (`status` is a string other than `completed`): pending, so land waits;
  - the run is over, concluded `cancelled`, is below its third attempt (`run_attempt` a number
    below 3), and among the annotations of the cancelled jobs of that attempt
    (`actions/runs/<id>/attempts/<n>/jobs`, then `check-runs/<job>/annotations`) one says
    `The run was canceled by @…` and none says `The job has exceeded the maximum execution time`:
    cancelled, and `awaitGate` re-runs that run's failed jobs;
  - anything else is red: a failed run, a timed-out job, the third attempt, a concurrency
    cancel, a run with no status or attempt, no `gate` run of `github-actions` at the head, and a
    run, jobs or annotations read that fails. `mitos-gate land` then stops as `stuck red`.

  A green `gate` is never read, and the reader writes only `pending`, `cancelled` or `failure`,
  so nothing merges that `mitos-gate land` would not merge on main. `mitos-gate land` and the
  snapshot are unchanged.

  What the REST bodies hold (runs 44314571686 and 44175226225, where `checks` hit 20m0s, against
  the cancels by `github-actions[bot]` in 44302006132 and by the owner in 43724947711): the run
  body says `status: completed, conclusion: cancelled` for both kinds. In `actions/runs/<id>/jobs`
  the timed-out job and a cancelled one look the same: `conclusion: cancelled`, the running step
  `cancelled`, the later steps `skipped`, no other field. Its check run (`check-runs/<job id>`)
  also says `cancelled`, with no title or summary. Only the check run's annotations differ: the
  timed-out `checks` job has a `failure` annotation `The job has exceeded the maximum execution
  time of 20m0s` and no cancel annotation, and a cancelled job has `The run was canceled by
  @github-actions[bot].` (or `@kitimark.`). Both have `The operation was canceled.` Over all 197
  cancelled `ci` runs to 2026-11-28, 177 carry `The run was canceled by @…` on a cancelled job and
  no timeout annotation, the two timed-out runs carry the timeout annotation and no cancel
  annotation, and 18 runs from before the workflow dropped its concurrency group carry only
  `Canceling since a higher priority waiting request for ci-N exists`, or no failure annotation.
  The last kind reads red, which only stops land; today's workflow cancels a superseded run
  through `cancel-superseded`, as `github-actions[bot]`. If GitHub rewords either annotation, the
  reading fails closed: a cancel reads red and land stops.

  How each required behaviour maps to `land.test.sh` (each case runs once with a `failure` and
  once with a `cancelled` snapshot `gate`; the bodies are the real REST bodies of those runs, cut
  to the fields the reader reads, served for run 901 of the fake):

  | Behaviour | Cases | Mutants the suite kills |
  | --- | --- | --- |
  | 1. a red `gate` whose run is not over is pending | `... whose run is re-running (44302006132 at attempt 2, in progress) waits as pending` (the body as GitHub reports a re-run: `in_progress`, `conclusion: null`, `run_attempt: 2`), `... whose re-run is queued waits as pending` | `a run that is not over is red` (round 1's fault), `... is re-run`, `... is green` |
  | 2. a real cancel reads as cancelled, the re-run rule unchanged | `... whose run github-actions[bot] cancelled (44302006132) is re-run`, `... whose run kitimark cancelled at its second attempt (43724947711) is re-run`, the re-run that fails, the step at another head | `a cancelled gate is not read from its run`, `a failed gate is not read from its run` (main's `land.sh`), `the jobs read are those of the first attempt`, the newest, app and head mutants of `gate_run`, `a run at the head is re-run for a step at another head` |
  | 3. a timeout, a failed run and an unread run stay red | `... whose run timed out (44314571686 ...)`, `(44175226225 ...)`, `... has a timed-out job is red, though github-actions[bot] cancelled another` (the jobs of 44314571686 with the cancelled `gate` job of 44302006132), `... a concurrency group cancelled ... (42628265474)`, `... whose run failed (46200092429)`, `... failed is red, whatever its jobs say`, no status, no attempt, and the reads of the run, its jobs and an annotation that fail | `a cancelled run is read as cancelled whatever its jobs say` (round 1's fault), `a timed-out job does not make the run red`, `a cancel by no actor is read as cancelled`, `a failed gate is read as cancelled whatever its run`, `a job whose annotations cannot be read is skipped`, `a run with no status waits`, `a run with no attempt number is re-run`, `a gate its run does not show cancelled waits` and `... is re-run` |
  | 4. the attempt limit stops | `... whose run was cancelled at its third attempt is red, and does not wait` (43724947711 at `run_attempt: 3`) | `a third attempt is re-run`, `a gate its run does not show cancelled waits` (main waited here) |
  | 5. nothing merges on a `gate` that is not green | every case above checks the answer and the writes, and the cases of 1 to 4 check the `gate` that `mitos-gate land` is asked about; `a green gate whose run was cancelled merges` with no read of the run | `a run that is not over is green`, `a cancelled run is green`, `a gate of any state is read from its run` |
- Pins. The three action references that `checks-eval` copies from `checks` were pinned to the
  commits their `v4` tags named (`actions/checkout` v4.4.0, `actions/cache` v4.3.0), the same
  pins `land.yml` used. #167 moved the third-party pins. `checks-eval` checks out at v7.0.1
  `3d3c42e5aac5ba805825da76410c181273ba90b1` and calls `./.github/actions/setup`. The setup
  action and `land.yml` use cache and cache/restore v6.1.0
  `55cc8345863c7cc4c66a329aec7e433d2d1c52a9`. `ci.yml` uploads with upload-artifact v7.0.2
  `cf430e030ddbb5b0abf93d22962f4752f3646cd9` and downloads with download-artifact v8.0.2
  `9000827ccba6bdab643e8b6fd33ac0654aef8333`. `land.yml` also uses create-github-app-token
  v3.3.0 `64ab729a6294000f5aa4a4bc0b73d1f32bc45510`.
- The test's bound. Round 1 gave each `ci-trust.test.sh` case a 60 s `timeout`, and a case that
  expected a nonzero exit took the bound's 124 for that exit, so a copy of `ci-trust.sh` that
  printed its failure and then hung passed. Round 3 fails any case that the bound cut, whatever
  exit it expected. A copy whose EXIT trap sleeps runs one expected-zero and one expected-nonzero
  case under a 2 s bound, and the suite must fail both, which adds about 4 s.

## Done when
- [x] all `checks` pass locally
- [x] no `sorry`, no new axioms
- [x] run-log record written (ops/runs/)
