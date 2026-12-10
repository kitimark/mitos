---
name: mitos-maintain-verification-skill
description: "Keep a generated verify-<slug> skill true to the app as it changes: the pstack maintain-verification-skill skill with this repository's skill layout. Use for /mitos-maintain-verification-skill."
disable-model-invocation: true
---

# mitos maintain-verification-skill

Read the **mitos-pstack** skill. Then read the pstack **maintain-verification-skill** skill, `.claude/skills/pstack/skills/maintain-verification-skill/SKILL.md` in Claude Code or `.agents/skills/maintain-verification-skill/SKILL.md` elsewhere, and follow it with the changes below.

## Changes

- **Target.** The skill to maintain is usually `.agents/skills/verify-<slug>/`. With several candidates, ask in chat with numbered options. With none, point at the **mitos-create-verification-skill** skill.
- **Roster.** The skill keeps its roster row and canonical policy as the **mitos-create-verification-skill** skill gives them. Run `python3 .agents/scripts/agents-skills.py check` before handoff.
