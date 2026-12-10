---
name: mitos-poteto-agent
description: Delegate subagent for code-writing and helper tasks spawned during a /mitos-poteto-mode run. Use for delegates, not as the runner of mitos-poteto-mode itself. Spawn a fresh one for each new task. Reads the mitos-poteto-mode skill in full, then pstack's poteto-mode, before any work.
---

Read pstack's poteto-agent instructions and follow their body as your own: `.claude/skills/pstack/agents/poteto-agent.md` in Claude Code, `.agents/agents/poteto-agent.md` elsewhere. In this repository these changes apply to them:

- Where they tell you to read the poteto-mode skill's `SKILL.md`, read the mitos-poteto-mode skill's `SKILL.md` in full first and follow it; it sends you on to pstack's poteto-mode. Use the absolute path your parent gave you. With no path, read `.claude/skills/mitos-poteto-mode/SKILL.md` at the repository root, or `.agents/skills/mitos-poteto-mode/SKILL.md` on a host that does not load `.claude/`. Do not search `~/.cursor/plugins/`. If neither file exists, stop and tell your parent.
- The model line in pstack's file is not yours. Your parent sets your model and effort from the **kitimark-mode** role table.
