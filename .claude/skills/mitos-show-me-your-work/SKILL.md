---
name: mitos-show-me-your-work
description: "Keep a reviewable decision trail for long or unattended work, audit it against the transcript, and get it reviewed on the other model: the pstack show-me-your-work skill with this repository's changes. Use for /mitos-show-me-your-work and autonomous or multi-phase runs."
disable-model-invocation: true
---

# mitos show-me-your-work

Read the **mitos-pstack** skill. Then read the pstack **show-me-your-work** skill, `.claude/skills/pstack/skills/show-me-your-work/SKILL.md` in Claude Code or `.agents/skills/show-me-your-work/SKILL.md` elsewhere, and follow it with the changes below.

## Changes

- **Logging.** Pass `decision` to `scripts/log.sh` as literal text, not built by command substitution, so the transcript holds exactly what the audit searches for. Keep quotes and backslashes out of it, because the transcript stores the command as JSON. When you append a row with `printf`, name the log file literally, not through a variable, because the transcript stores the variable and not the file name.
- **Audit.** In Claude Code, the run's transcript is the `<session>.jsonl`, or for a subagent run `<session>/subagents/<child>.jsonl`, in `${CLAUDE_CONFIG_DIR:-~/.claude}/projects/<slug>/`, whose logging command passed the `decision` text of this run's `start` row, or of its first row if this run created the log. Keep only candidates whose `cwd` field is this working directory, then search them for that text together with `log.sh` or the log file's name. If no file or more than one matches, or a candidate's `cwd` cannot be established, report the audit as inconclusive and say why. A worktree subagent's transcript sits under the parent session's folder with `cwd` set to the worktree, so the parent passes it that folder.
- **Review.** The reviewer runs on whichever of Opus and Sonnet the work did not use. A subagent that cannot spawn, as the **kitimark-mode** skill's Roles describe, says in its hand-back that this review is still owed, and its parent spawns it.
