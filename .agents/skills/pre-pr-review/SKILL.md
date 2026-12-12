---
name: pre-pr-review
description: "Review the committed diff and draft PR evidence against the issue and current rules."
disable-model-invocation: true
---

# Pre-PR review

Read the governing rules on `origin/main`. Compare the committed head to its merge base.
Run `.claude/scripts/pre-pr-check.sh --base origin/main --body-file <draft>` with the draft
outside the worktree. Supply `--task` only to check an existing scope list.

Check the issue's acceptance cases, run the command and reproduce the failure. Look for
drift, missing tests and unrelated changes. Ask a specialist when risk warrants it.
Keep required independent model review. Fix blockers and rerun affected checks on later
heads. Identify owner-controlled paths in the PR. Follow `docs/process.md` for evidence
and follow-ups. No reviewer roster or review section is required.
