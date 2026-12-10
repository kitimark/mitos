---
name: mitos-swarm
description: "Fan out N workers to cover slices, race identical briefs or verify, and return one report: the pstack swarm skill with this repository's worker model and worktrees. Use for /mitos-swarm, coverage matrices, races, gauntlets and exploration partitions."
disable-model-invocation: true
---

# mitos swarm

Read the **mitos-pstack** skill. Then read the pstack **swarm** skill, `.claude/skills/pstack/skills/swarm/SKILL.md` in Claude Code or `.agents/skills/swarm/SKILL.md` elsewhere, and follow it with the changes below.

## Changes

- **Worker model** (Phase A, step 3). Run the workers on Sonnet. For an advisory review of someone else's work, choose the other model. If the host rejects a model, let the worker run on the parent model, and say so.
- **Fan out** (Phase B). Each worker runs as a general-purpose subagent in its own worktree. Leave out the worktree only when the worker needs the main checkout, such as a running app or state that exists only there. An isolated worktree starts from the default branch, so when a worker must start from anything else, give it the exact commit and tell it to check that commit out first. Worktrees share the repository's objects, so an unpushed commit works too.
