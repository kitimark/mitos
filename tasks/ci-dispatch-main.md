# ci-dispatch-main: start ci.yml on main by hand

phase: n/a (CI and toolchain milestone; the owner's request in chat, context in #894)
goal: the owner can start `ci.yml` on `main` by hand, and that run saves the Lean caches and passes `gate` as a push to `main` does, while a manual run on any other ref saves nothing and fails `gate`
statement: none (tooling task)
touches: .github/workflows/ci.yml, .github/workflows/nightly.yml, .github/actions/setup/action.yml, .github/scripts/ci-trust.sh, .github/scripts/ci-trust.test.sh, .github/scripts/vendor-provenance.sh, .github/scripts/vendor-provenance.test.sh, .github/scripts/cache-key.test.sh, .github/scripts/gate-tests.test.py, gate/MitosGate/Workflow/CiPins.lean, gate/workflow-pins-check.py, this task, its run log
must_not_touch: statements.lock, models.lock, core/, eval/, .github/workflows/land-command.yml, plan/, .claude/
checks: lake build, gate/workflow-pins-check.py through `mitos-gate workflow pins`, gate/cache-logs-test.sh, gate/workflow-diff.sh, .github/scripts/ci-trust.test.sh, vendor-provenance.test.sh, cache-key.test.sh, cheat-shard.test.sh, gate-tests.test.py, hosted CI at the head
budget: 6 iterations · 3h wall · tokens unmetered
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

`ci.yml` ran only on a push to `main` and on pull requests. `/land` (`land-command.yml`) merges
with the workflow's `GITHUB_TOKEN`, and GitHub starts no workflow from a push made with that
token. So CI has not run on `main` since run 47515817230 on Dec 5, including after the Land
merges of #794 (20fc00c) and #733 (5442fe9). The Lean caches are saved only from `checks` on
`main` (#168). #794 added new `run/` cache keys, so the `run-project` and `gate-tests (2)` jobs
of #894 built Lean cold and hit their 20-minute limits (run 47707369459). Whether Land should
start CI is a separate decision and stays out of this task.

Superseded for the cache: since the CI v2 PR, `ci.yml` saves nothing, and `main-cache.yml` saves
main's Lean tree after a push, a successful Land or a manual run. The manual refill is
`gh workflow run main-cache.yml --ref main`. A manual `ci.yml` run on `main` still runs every check.

## Design

depth: build: the workflow, the action, the two scripts, the Lean pins and their tests
revisit_when: Land starts CI on its own merges, or a workflow other than `ci.yml` needs the setup action to save
modules:

| File | Topic |
| --- | --- |
| `.github/workflows/ci.yml` | a `workflow_dispatch` trigger with no inputs. `checks`, `checks-eval`, `gate-tests`, `cheat-shard`, `plugins` and `prove` run on a push, on a manual run whose ref is `refs/heads/main`, and on a content pull-request event. `gate` passes `github.ref` to the aggregate as `EVENT_REF` |
| `.github/actions/setup/action.yml` | the elan and lake caches save on a push or a manual run, only on `refs/heads/main`, and the restore steps are the exact complement |
| `.github/workflows/nightly.yml` | `full` and `canary` pass `save: "false"`. Nightly can be run by hand, and before this change its runs never saved, because its event is `schedule` or `workflow_dispatch` (#168) |
| `.github/scripts/ci-trust.sh` | a manual run on `refs/heads/main` is a push: prove's own result, no labels, no poll. A manual run on any other ref fails `check` and `aggregate` before anything else |
| `.github/scripts/vendor-provenance.sh` | a manual run has no earlier commit, so it compares the vendored bytes with upstream in full |
| `gate/MitosGate/Workflow/CiPins.lean` | the trigger map is exactly `push`, `pull_request` and `workflow_dispatch`, the last with an empty value; the `checks` condition is the new text |
| tests | `ci-trust.test.sh`, `vendor-provenance.test.sh`, `cache-key.test.sh` and `workflow-pins-check.py` hold the cases below. `gate-tests.test.py` holds `prove`'s event rule to `checks`' rule, as it already holds the three other jobs' |

types: none
statements: `CiPins.TriggerCoverage` gains `textAt? ci dispatchPath = some ""`, proved from `check` by `approvedTriggers_sound` as before
reuse: `Workflow.PinNode`'s readers, the existing mutation harness in `workflow-pins-check.py`, the stubs in `ci-trust.test.sh`
library: none. `CiPins.lean` uses `Workflow.PinNode.textAt?`, `keysAt`, `nodeAt` and `seqAt?`, which it already imports, and Init's `decide_eq_true_eq` and `Bool.and_eq_true` in the proof. No Mathlib or Batteries name covers a decoded workflow node
fixtures: the dispatch cases in `ci-trust.test.sh` (each of twelve refs other than `refs/heads/main`, under `check` and `aggregate`, with prove `success` and `skipped`), the nightly and record mutations in `cache-key.test.sh`, and the trigger and condition mutations in `workflow-pins-check.py`
threat_model: see the PR body. In scope: (1) a manual run on any ref other than `refs/heads/main` (another branch, a pull request's head branch, a tag) saves no elan or lake cache, runs no checks job, and leaves a failing `gate` check at its commit, so it cannot put a passing `gate` on a pull request's head without the label rule; (2) a manual run of `nightly.yml` or `record.yml` saves no Lean cache through the widened save condition; (3) a manual run on `main` saves only from `checks`, as a push does; (4) a trigger set other than exactly push to `main`, the five pull-request activities and a dispatch with no inputs is refused by the workflow pins; (5) the gate step's event or ref replaced by a constant is refused by `ci-trust.test.sh`. Out of scope: who may start a manual run (anyone with write access, as for a re-run); a manual run on another ref turning that commit's `gate` red, which fails closed and a re-run of the pull request's own run restores; Land starting CI; the bubblewrap `.deb` cache, which already saves on any event; the code on `main` itself, which a push already runs; `pr-state.sh` showing only push runs as main's latest CI run
cut_line: the trigger, the conditions, the nightly opt-out, the two scripts, the pins and their tests. Land starting CI is not in this task
deferrals: `pr-state.sh` reads main's latest CI run with `event=push`, so it does not show a manual run (filed in the PR's follow-up issue)
owner_decisions: the owner asked for this trigger in chat. Every changed file is under `.github/` or `gate/`, so the owner merges; no file needs `spec-approved`

## Done when

- [x] `lake build` and the workflow pins pass locally
- [x] the script tests pass locally
- [ ] hosted CI is green at the head
- [x] run-log record written
