# tasks/501-pr-state-unanswered.md

phase: none (stopgap, not a plan row; #501, PR 3a of #502)
goal: `pr-state.sh`'s two unanswered classifiers use the same app rule as `watch-github.sh`, so a typed owner comment that ends with a footer is unanswered words and answers nothing.
statement: none (tooling task)
touches: .claude/hooks/pr-state.sh, .claude/hooks/pr-state.test.sh, tasks/501-pr-state-unanswered.md, ops/runs/
must_not_touch: statements.lock, models.lock, core/, eval/cheats/, gate/, .github/, docs/process.md, .claude/scripts/watch-github.sh
checks: bash .claude/hooks/pr-state.test.sh, bash .claude/scripts/gh-api-rest.test.sh, bash .claude/scripts/sourced-bash.test.sh, shellcheck -x .claude/hooks/pr-state.sh, the run-log check
budget: 20 iterations · 2h wall · 1M tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

PR 3a of `tasks/502-watch/PR-SEQUENCE.md` and `tasks/502-watch/HANDOVER.md`. The tested change started from `tasks/502-watch/sketch/.claude/hooks/pr-state.pr3a.diff`. The watcher half is `tasks/501-outside-footer-posts.md`. Together they finish #501. This file is separate so the two PRs do not edit one task file.

## Design

The slice is PR 3a of `tasks/502-watch/PR-SEQUENCE.md`. This file names it and does not restate the sketch.
depth: build. The sketch diff ran against `main` at `7dfd6cb`, and it applies on current `main`.
revisit_when: none. PR 3 of the same sequence replaces these classifiers with `mitos-gate watch unanswered`.
modules: `.claude/hooks/pr-state.sh` owns the two jq classifiers (`full_thread_unanswered` and `owner_unanswered_by_thread`).
types: none
statements: none
reuse: the hook's existing `footer` test and the issue-comment pages it already fetches
library: none. The change is jq in a bash hook, and no Lean file is touched.
fixtures: the three new cases in the sketch diff, plus the existing case with no app key, which stays green
threat_model: none. The change classifies posts the hook already reads. It adds no check, and it grants no new GitHub call.
cut_line: the two classifiers. Review comments and reviews keep the footer rule.
deferrals: none in this PR. The own-footer wording in #629, #511 and #512 waits on the owner.
owner_decisions: none. Default 5b leaves the review routes on the footer.

## Done when

- [x] `pr-state.test.sh` passes, including the three new cases, and the existing cases stay green
- [x] `gh-api-rest.test.sh`, `sourced-bash.test.sh` and `shellcheck -S warning -x .claude/hooks/pr-state.sh` pass. `shellcheck -x` still reports info SC2015 on line 55, which is already on `main`.
- [x] run-log record written (`ops/runs/`)
