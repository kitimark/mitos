---
name: mitos-create-verification-skill
description: "Generate a project-local skill that drives the real app and proves behavior: the pstack create-verification-skill skill with this repository's skill layout. Use for /mitos-create-verification-skill."
disable-model-invocation: true
---

# mitos create-verification-skill

Read the **mitos-pstack** skill. Then read the pstack **create-verification-skill** skill, `.claude/skills/pstack/skills/create-verification-skill/SKILL.md` in Claude Code or `.agents/skills/create-verification-skill/SKILL.md` elsewhere, and follow it with the changes below.

## Changes

- **Where the skill goes.** Write it to `.agents/skills/verify-<slug>/`, not `.cursor/skills/` or `.claude/skills/`. Its frontmatter has `name` matching the folder, a non-empty `description`, and the explicit-invocation flag set to true. Also write `.agents/skills/verify-<slug>/agents/openai.yaml` as the canonical policy, byte for byte:

  ```yaml
  policy:
    allow_implicit_invocation: false
  ```
- **Roster.** A generated `verify-<slug>` name is not exempt from the roster. Add this tab-separated row to `.agents/scripts/agents-roster.tsv`, with both hash cells a hyphen, and run `python3 .agents/scripts/agents-skills.py check` before handoff:

  ```
  verify-<slug>	rewrite	none	explicit	kept	-	-
  ```
