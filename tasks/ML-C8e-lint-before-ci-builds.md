# tasks/ML-C8e-lint-before-ci-builds.md

phase: 2
goal: CI runs gate 0 and gate 1 on every judged file of examples/acme before any step builds those files outside the sandbox, and skips the build when gate 1 rejects one.
statement: none (CI task)
touches: .github/workflows/ci.yml, .github/workflows/nightly.yml, .github/scripts/accept-plugins.sh, .github/scripts/accept-plugins.test.sh, gate/Main.lean, gate/MitosGate/Accept.lean, this file, ops/runs/
must_not_touch: statements.lock, models.lock, core/, eval/cheats/, examples/, lakefile.toml, lake-manifest.json, .github/scripts/ci-trust.sh, .github/scripts/ci-trust.test.sh, docs/process.md
checks: build, gate/workflow-test.sh, gate/workflow-select-test.sh, accept-toy, accept-plugins.test.sh, a real PR run
budget: 2 iterations · 2h wall · 120k tokens
escalation: hint → stronger model → revisit with the owner

## Context

Part of #595 and #661. Row 1 of ML-C8, issue #703.

`checks-eval` in `ci.yml` ran `cd examples/acme && lake build` before `accept-plugins.sh --record`. That build runs on the runner, outside the sandbox. A judged file can run there through `#eval` or `run_cmd`, which gate 1 rejects only at the later accept. `nightly.yml` job `full` had the same order. A `workflow_dispatch` of nightly can target a branch.

`mitos-gate accept` ran gate 2's sandbox build as soon as gate 1 passed. The shell could not stop it. The row's issue listed `gate/` under must-not-touch because the design assumed the existing command could stop. It cannot. This PR adds `--lint-only` on `accept` and does not change the verdict of an accept that does not pass the flag.

#651 also edits `.github/` (`ci-trust.sh`, its test, and one bullet in `docs/process.md`). This PR does not touch those files. #651 lands after this one.

## Design

depth: build for the order. The proof run is a throwaway PR.
revisit_when: none
modules:
- `gate/MitosGate/Accept.lean` owns the stop. `Config.lintOnly` returns after gate 0 and gate 1, before `judge`. It does not write a record.
- `gate/Main.lean` owns the flag `--lint-only`. It refuses `--lint-only` together with `--skip-lint`.
- `.github/scripts/accept-plugins.sh` owns the mode. `--lint-only` runs the same plugin loop as `--record`, passes `--lint-only`, and does not record.
- `.github/workflows/ci.yml` job `checks-eval` owns the order. The step `Judged files pass gate 1 before any build` is before `Example workspace builds`.
- `.github/workflows/nightly.yml` job `full` owns the same order. The issue named `ci.yml` only. Nightly builds the same workspace, so the same step is there.
types: none
statements: none
reuse: `accept-plugins.sh` and `mitos-gate accept` gates 0 and 1.
library: none
fixtures:
- `accept-plugins.test.sh` A14 to A16. A14 checks two `--lint-only` calls and no record and no build. A15 checks a rejection stops the script. A16 checks both workflows lint before `cd examples/acme && lake build`.
- The real proof is a throwaway PR. It adds `Plugins/BannedEval.lean` with `#eval IO.println "ran"`, lists that plugin, and adds an `accepted/` name so the set check reaches the gate. The lint step fails, `Example workspace builds` does not run, and the job log has no line `ran`. The branch is deleted.
cut_line: ships the order. It does not sandbox the workspace build.
deferrals:
- Sandboxing the workspace build itself is #720.
- ML-C8d places `lock-models --check` after this step, because that command builds models once it writes meaning lines. This step does not call it.
owner_decisions:
- Owner call 10 of #661 is open. Default, built here: yes, lint before the workspace build, as its own PR, now.

## Done when

- [ ] the throwaway PR run, linked from the PR body
- [ ] the CI workflow tests pass
- [ ] run-log record written (ops/runs/)
