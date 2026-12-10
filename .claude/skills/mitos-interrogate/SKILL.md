---
name: mitos-interrogate
description: "Adversaries try to break a change or a design, and only findings a run proves survive: the pstack interrogate skill with this repository's adversaries. Use for /mitos-interrogate, 'adversarial review', 'challenge this', 'stress test this code' or 'tear this apart'."
disable-model-invocation: true
---

# mitos interrogate

Read the **mitos-pstack** skill. Then read the pstack **interrogate** skill, `.claude/skills/pstack/skills/interrogate/SKILL.md` in Claude Code or `.agents/skills/interrogate/SKILL.md` elsewhere, and follow it with the changes below.

## Changes

- **Adversaries** (Fan out). Take the runners from the **mitos-arena** skill, Opus and Sonnet. Spawn each adversary as a general-purpose subagent in its own worktree. Have it check out your `HEAD` commit first, because an isolated worktree starts from the default branch, then copy the scope's uncommitted changes in.
