---
name: mitos-arena
description: "Run N candidates on one task, cross-judge them, pick a base and graft from the rest: the pstack arena skill with this repository's runners and judge. Use for /mitos-arena, design or code bakeoffs, or when another mitos skill runs arena."
disable-model-invocation: true
---

# mitos arena

Read the **mitos-pstack** skill. Then read the pstack **arena** skill, `.claude/skills/pstack/skills/arena/SKILL.md` in Claude Code or `.agents/skills/arena/SKILL.md` elsewhere, and follow it with the changes below.

## Changes

- **Runners** (Phase A, step 3). Default to two, one on Opus and one on Sonnet. If the host rejects a model, run that seat on the other model and say so.
- **Fan out** (Phase B). A candidate that writes into the repository gets its own worktree. An isolated worktree starts from the default branch, so give each candidate the commit to start from and tell it to check that commit out first, then copy in any uncommitted changes it needs. The prompt carries the task and the grounding, never the rubric.
- **Judge** (Phase C). One read-only judge, told not to edit files and spawned as a read-only agent type where the host has one, such as Claude Code's `Explore`, on whichever of Opus and Sonnet the parent does not run on. If you do not know the parent's model, use Sonnet and say that the model check did not run. If the host rejects that model, skip the judge, pick the base alone in Phase D, and say so.
