---
name: mitos-automate-me
description: "Draft or update a personal -mode skill from the user's history and answers: the pstack automate-me skill with this repository's paths and tools. Use for /mitos-automate-me, 'automate me', or 'create/update my -mode skill'."
disable-model-invocation: true
---

# mitos automate-me

Read the **mitos-pstack** skill. Then read the pstack **automate-me** skill, `.claude/skills/pstack/skills/automate-me/SKILL.md` in Claude Code or `.agents/skills/automate-me/SKILL.md` elsewhere, and follow it with the changes below.

## Changes

- **Where skills live.** Look for an existing mode skill in `.claude/skills/*-mode/` and `~/.claude/skills/*-mode/`. A new mode goes in `.claude/skills/<handle>-mode/SKILL.md`, or `~/.claude/skills/<handle>-mode/` for a personal one. A project skill here also needs its roster row and `.agents` copy (`.claude/README.md`, Neutral copy).
- **Transcripts.** In Claude Code they are `${CLAUDE_CONFIG_DIR:-~/.claude}/projects/<slug>/*.jsonl`, where `<slug>` is the working directory with every character other than a letter or digit changed to `-`. Two paths can share a slug, so keep only the files whose `cwd` field is this working directory. In a cloud session the container holds only the current session's transcript; read earlier sessions with the `list_sessions` and `list_events` tools when you have them, and otherwise mine what exists and say how thin it is.
- **Mining.** Run the slice miners in parallel on Sonnet, and do the clustering yourself.
- **Questions.** Ask one or two questions with 2 to 4 options each, allowing several answers for category questions, then one free-form question.
- **Shape.** Read an existing mode skill here, such as **kitimark-mode**, for granularity, not poteto-mode. Author with the `skill-creator` skill when it is available, and directly otherwise.
