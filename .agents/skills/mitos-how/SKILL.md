---
name: mitos-how
description: "Explain how a part of the code works, with a read-only explainer: the pstack how skill with this repository's model. Use for /mitos-how, 'how does X work', code walkthroughs before changing something, and placement or ownership questions."
disable-model-invocation: true
---

# mitos how

Read the **mitos-pstack** skill. Then read the pstack **how** skill, `.claude/skills/pstack/skills/how/SKILL.md` in Claude Code or `.agents/skills/how/SKILL.md` elsewhere, and follow it with the changes below.

## Changes

- **Explainer** (step 1). Run it read-only on Opus, and tell it not to edit files. Pick its effort for the job, per the Subagents section of the **mitos-poteto-mode** skill.
