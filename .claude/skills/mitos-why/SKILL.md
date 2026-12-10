---
name: mitos-why
description: "Answer why code is shaped as it is from the record, with citations: the pstack why skill with this repository's GitHub routes. Use for /mitos-why, 'why does X work this way', design rationale, regressions and postmortems."
disable-model-invocation: true
---

# mitos why

Read the **mitos-pstack** skill. Then read the pstack **why** skill, `.claude/skills/pstack/skills/why/SKILL.md` in Claude Code or `.agents/skills/why/SKILL.md` elsewhere, and follow it with the changes below.

## Changes

- **PR discussions.** Where GitHub GraphQL is blocked, as in Claude Code sessions, `gh pr view` fails. Read the PR with `gh api repos/{owner}/{repo}/pulls/<number>` and its `/comments` and `/reviews` routes, plus the conversation at `repos/{owner}/{repo}/issues/<number>/comments`, or use the GitHub MCP tools (**Forge** in the **mitos-poteto-mode** skill).
