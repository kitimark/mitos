# tasks/621-lock-case-isolation.md

phase: 2
goal: Each of the three lock-package cases from #605 fails only for the rule it names, and a claude.ai/code/project/ link is refused and cleaned the way a session link is.
statement: none (tooling task)
touches: gate/MitosGate/Lock.lean, gate/lock-package-test.sh, .claude/scripts/open-pr.sh, .claude/scripts/open-pr.test.sh, .claude/hooks/check-no-session-link.sh, .claude/hooks/check-no-session-link.test.sh, .claude/hooks/pr-state.sh, .claude/hooks/pr-state.test.sh, CLAUDE.md, this task, one run record
must_not_touch: statements.lock, models.lock, core/, eval/cheats/, .github/, plan/, docs/process.md, gate/Main.lean, gate/MitosGate/Imports.lean
checks: gate/lock-package-test.sh, .claude/scripts/open-pr.test.sh, .claude/hooks/check-no-session-link.test.sh, .claude/hooks/pr-state.test.sh, imports, lock --check, runlog
budget: 3 iterations · 2h wall · tokens unmetered
escalation: hint → stronger model → split the link scripts from the lock cases

## Context

Follow-up [#621](https://github.com/kitimark/mitos/issues/621), from the passing verdict on
[#605](https://github.com/kitimark/mitos/pull/605). None of the four findings blocked. Milestone
12 also holds #649, #650 and #703. This task does not edit the files those rows name.

## Design

depth: build
revisit_when: none
modules:
- `gate/lock-package-test.sh`: the three cases. The disagree case copies `core/Mitos/Core` before
  the check, and all three require `statements.lock up to date` and `every spec module is reached`
  beside the refusal line. The `..` case checks the toy spec's own `statements.lock`.
- `gate/MitosGate/Lock.lean`: `LeanPathStep.manifestRefused` is the root manifest that does not
  parse. `leanPathStatus` returns 0 for `.clear` and `.manifestRefused`, and prints only
  `.blocked`. `manifestStatus` already refuses that manifest.
- `.claude/scripts/open-pr.sh` and `.claude/hooks/check-no-session-link.sh`: the private-link
  pattern is `claude.ai/code/session_` or `claude.ai/code/project/`.
- `.claude/hooks/pr-state.sh`: the same pattern, so an open body that still holds either link is
  named. Same fault as the two scripts the issue names.
- `CLAUDE.md`: the attribution bullet names the project link. The hook cites that bullet.
types: none
statements: none
reuse: the existing case text and the session-link regex. No new checker.
fixtures: the three lock cases, the project-link cases in `open-pr.test.sh` and
`check-no-session-link.test.sh`, and the project-link body in `pr-state.test.sh`.
library: none. `Lock.lean` keeps its current imports. No library lemma replaces this change.
cut_line: the three cases and the project-link refusal. No other lock case, and no change to
what `lock --check` prints when the manifest parses.
deferrals: none
owner_decisions: `leanPathStatus` returns 0 on a manifest `manifestStatus` already refuses,
instead of a second silent exit 1. This is the builder's call. Its reason is the finding in
#621. With `manifestStatus` correct, `lock --check` on a bad manifest still exits 1 and still
prints the manifest line. The silent second exit was what let the "not JSON" case pass when
`manifestStatus` returned 0 after printing.

## Done when
- [x] all `checks` pass locally
- [x] each of the three cases fails on the older fixture or on the named mutation
- [x] no `sorry`, no new axioms
- [x] run-log record written (ops/runs/)
