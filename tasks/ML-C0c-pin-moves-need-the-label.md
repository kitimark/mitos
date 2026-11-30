# ML-C0c: Pin changes need spec approval

phase: 2
goal: CI requires the owner's existing spec-approved label when a repository or core pin path changes.
statement: none (CI task)
touches: .github/scripts/ci-trust.sh, .github/scripts/ci-trust.test.sh, docs/process.md, tasks/ML-C0c-pin-moves-need-the-label.md, ops/runs/
must_not_touch: statements.lock, models.lock, gate/, eval/cheats/, core/, lakefile.toml, lake-manifest.json
checks: ci-trust.test.sh, Bash syntax, focused gate workflow assertions, pre-pr check
budget: 2 iterations · 2h wall · 120k tokens
escalation: hint → stronger model → revisit with the owner

## Context

[#651](https://github.com/kitimark/mitos/issues/651), part of #595. The Libraries section from #716 is on main.

## Design

depth: build with focused shell checks
revisit_when: after a live PR that moves a pin
modules: ci-trust.sh owns path selection; ci-trust.test.sh pins label and path behavior
types: none
statements: none
reuse: existing NUL-delimited git diff and exact spec-approved label lookup
library: none; no Lean source changes
fixtures: each of four pin paths with and without approval; root lakefile and unrelated manifests excluded
cut_line: exact path expansion only; no new ruleset, push check or network call
deferrals: a live pin-only PR probe is separate from this implementation PR
owner_decisions: the owner reviews and merges this trust-infrastructure change

## Done when

- [x] Focused shell checks and Bash syntax pass locally.
- [ ] Hosted verification of a real PR changing a pin.
