# tasks/501-outside-footer-posts.md

phase: none (stopgap, not a plan row; #501, and the watcher half of #629)
goal: An issue comment is judged by the GitHub app that posted it, so a typed owner comment that ends with an agent's footer is still the owner's words, and a comment from any app other than Claude's is reported.
statement: none (tooling task)
touches: .claude/scripts/watch-github.sh, .claude/scripts/watch-github.test.sh, .claude/skills/kitimark-mode/SKILL.md, .agents/skills/kitimark-mode/SKILL.md, .agents/scripts/agents-roster.tsv, tasks/501-outside-footer-posts.md, ops/runs/
must_not_touch: statements.lock, models.lock, core/, eval/cheats/, gate/, .github/, docs/process.md, .claude/hooks/pr-state.sh
checks: bash .claude/scripts/watch-github.test.sh, bash .claude/scripts/gh-api-rest.test.sh, bash .claude/scripts/sourced-bash.test.sh, shellcheck -x .claude/scripts/watch-github.sh, python3 .agents/scripts/agents-skills.py stamp then check, one real WATCH_POLLS=1 run
budget: 20 iterations · 2h wall · 1M tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

The structural fix in #501, as PR 1 of `tasks/502-watch/PR-SEQUENCE.md` and `tasks/502-watch/HANDOVER.md`. The tested change started from `tasks/502-watch/sketch/.claude/scripts/watch-github.pr1.diff`. `pr-state.sh` takes the same rule in a following PR (PR 3a). #629's own-footer lines stay out of this PR: the owner has not picked the wording.

## Design

The slice is PR 1 of `tasks/502-watch/PR-SEQUENCE.md`. This file names it and does not restate the sketch.
depth: build. The sketch diff ran against `main` at `7dfd6cb`, and it applies on current `main`.
revisit_when: none. PR 3 of the same sequence replaces this classifier with `mitos-gate watch unanswered` after its dependencies merge.
modules: `.claude/scripts/watch-github.sh` owns the issue-comment classifier (`via`, `ic_words`, `ic_agent`, `ic_answer`). The two skill copies own the Watchers sentences that name that rule.
types: none
statements: none
reuse: the script's existing `footer`, `mine`, `clean` and seen-file key `comment <id>`
library: none. The change is jq in a bash script, and no Lean file is touched.
fixtures: the six PR 1 cases in `tasks/502-watch/PR-SEQUENCE.md`, five of them new in `watch-github.test.sh`
threat_model: none. The change classifies posts the script already reads. It adds no check, and it grants no new GitHub call.
cut_line: issue comments in `watch-github.sh`, and the Watchers sentences that describe them. Review routes keep the footer rule. `pr-state.sh` is the next PR.
deferrals: PR 3a (`pr-state.sh`) carries the same rule. The own-footer wording in #629, #511 and #512 waits on the owner.
owner_decisions: none in this PR. Default 5b in `tasks/502-watch.md` leaves the review routes on the footer until the Lean waiter.

## Done when

- [x] `watch-github.test.sh` passes, including the five new cases, and the existing cases stay green
- [x] `gh-api-rest.test.sh`, `sourced-bash.test.sh` and `shellcheck -x .claude/scripts/watch-github.sh` pass
- [x] `agents-skills.py check` passes after `stamp`
- [x] one real `WATCH_POLLS=1` run printed 5 lines
- [x] run-log record written (`ops/runs/`)
