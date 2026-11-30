# tasks/428-cursor-agent-link.md

phase: none (stopgap, not a plan row; #428)
goal: `pr-state.sh` names each open PR whose body holds a Cursor agent-id link, and the line does not print the id.
statement: none (tooling task)
touches: .claude/hooks/pr-state.sh, .claude/hooks/pr-state.test.sh, .claude/README.md, tasks/428-cursor-agent-link.md, ops/runs/
must_not_touch: statements.lock, models.lock, core/, eval/cheats/, gate/, .github/, docs/process.md, .claude/scripts/watch-github.sh, .claude/scripts/open-pr.sh
checks: bash .claude/hooks/pr-state.test.sh, bash .claude/scripts/gh-api-rest.test.sh, bash .claude/scripts/sourced-bash.test.sh, shellcheck -x .claude/hooks/pr-state.sh, the run-log check
budget: 20 iterations · 2h wall · 1M tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

Issue #428. Cursor's cloud-agent footer appends an agent-id link to a PR body, and a prompt cannot stop that append. The settled repo change is the same kind of flag the hook already prints for a session or project link: name the PR, do not print the id. #425 item 5 and #112 item 9 name the same footer. This PR does not check them off.

## Design

depth: build. The flag copies the session-link field and its output line.
revisit_when: none. A Cursor setting that stops the append, if one appears, is the rest of #428 and stays with the owner.
modules: `.claude/hooks/pr-state.sh` owns the `agent_link` field and the one output line. The test file owns the cases that pin it.
types: none
statements: none
reuse: the hook's `link` field, the `$op[0:10]` slice, and the `bad body` error on a non-string body
library: none. The change is jq in a bash hook, and no Lean file is touched.
fixtures: three new cases in `pr-state.test.sh` (the agents path, the `bcId` query key, and a `cursor.com` path that is not the agents path), plus the tenth open PR, which is inside the same slice of ten as the session-link line
threat_model: see the closed lists below. The flag is a catch-up line. It grants no new GitHub call.
cut_line: the flag and its tests. `open-pr.sh` is unchanged. A patch of the body does not stick while the platform re-appends the link, and the first revision stays until the owner deletes it.
deferrals: stopping the append at the source, and deleting the first revision. Both stay with the owner.
owner_decisions: none in this PR. The owner keeps any Cursor setting that would stop the append.

### In scope

- Among the first 10 open PRs the hook already reads, a body string that matches `cursor.com/agents` or `bcId=` is named on one line, and the matched id or URL is not printed.
- A body string that matches neither is not named on that line.
- A body that is not a string takes the same `bad body` error as the session-link field.

### Out of scope

- Comments, reviews, commit messages and issue bodies. The append lands in the PR body, and this scan already reads only open PR bodies.
- Open PRs past the tenth. The session-link line uses the same slice.
- Stopping the append, and deleting the first revision. Cursor staff said the cloud-agent buttons cannot be turned off, and only the owner can delete a revision, in the browser.
- Any spelling other than those two literals, including a different case, percent-encoding, an HTML entity, or `bcId` with no equals sign. The footer uses the two literals. A disguised spelling is not what this flag watches.
- Any other host. No issue names another product's agent-id link.
- A false naming, when a body contains one of the two literals for another reason. The line names the PR and prints no id. The owner reads the body.

## Done when

- [x] `pr-state.test.sh` passes, including the three new cases, and the existing cases stay green
- [x] `shellcheck -S warning -x .claude/hooks/pr-state.sh` passes. `shellcheck -x` still reports info SC2015 on line 55, which is already on `main`.
- [x] run-log record written (`ops/runs/`)
