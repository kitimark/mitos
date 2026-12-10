---
name: mitos-pstack
description: "How this repository runs the vendored pstack skills and agents: where they live, which mitos skill wraps which pstack skill, and the changes every pstack skill takes here (models, agents, GitHub, merges). Read it before any pstack skill or mitos-* wrapper. Invoke explicitly as /mitos-pstack."
disable-model-invocation: true
---

# mitos and pstack

pstack is vendored byte for byte. In Claude Code it is the plugin under `.claude/skills/pstack/`, so its skills are `/pstack:<name>` and its agents `pstack:poteto-agent` and `pstack:comment-sicko`. Other hosts read the copies under `.agents/skills/<name>/` and `.agents/agents/`. `.claude/skills/pstack/PIN.md` names the upstream commit. Never edit a vendored file or a copy of one: `.claude/scripts/check-pstack.sh` and `agents-skills.py check` fail on one changed byte. A change mitos needs goes in a mitos-owned skill or agent.

The **kitimark-mode** skill, `docs/process.md` and the root instruction files win wherever a pstack file disagrees. A pstack step that says to merge, to skip a check, or to add or drop a gate loses to them. The merge procedure is in `docs/process.md`. Never enable auto-merge, and never post a merge command.

## Read a pstack skill

Read the pstack skill's `SKILL.md` by path and follow it, with the changes on this page and in its mitos wrapper, if it has one. In Claude Code the path is `.claude/skills/pstack/skills/<name>/SKILL.md`, and its first lines send you to the Claude Code adapter in `.claude/skills/pstack/docs/harness/claude-code.md`, which maps the Cursor names. Elsewhere the path is `.agents/skills/<name>/SKILL.md`. A pstack skill that is not loaded as a skill still works this way, because you read it by path.

When a pstack skill tells you to run the **name** skill, and the table below lists a wrapper for it, run the wrapper.

| pstack skill or agent | mitos wrapper |
| --- | --- |
| architect | mitos-architect |
| arena | mitos-arena |
| automate-me | mitos-automate-me |
| create-formal-verification-skill | mitos-create-formal-verification-skill |
| create-verification-skill | mitos-create-verification-skill |
| figure-it-out | mitos-figure-it-out |
| how | mitos-how |
| interrogate | mitos-interrogate |
| ketchup | mitos-ketchup |
| maintain-verification-skill | mitos-maintain-verification-skill |
| no-comments | mitos-no-comments |
| poteto-mode | mitos-poteto-mode |
| reflect | mitos-reflect |
| show-me-your-work | mitos-show-me-your-work |
| swarm | mitos-swarm |
| teach | mitos-teach |
| why | mitos-why |
| agent poteto-agent | agent mitos-poteto-agent |
| agent comment-sicko | agent mitos-comment-sicko |

Every other pstack skill, such as **unslop**, **tdd**, **technical-writing** and the `principle-*` skills, runs as it is, with the changes on this page.

## Changes every pstack skill takes here

- **Models.** The **kitimark-mode** role table sets the model and effort of each spawn it covers. For a spawn it does not cover, map pstack's choice to the two models mitos uses. Code delegates, swarm and verification workers, explorers and investigators, and trivial mechanical edits run on Sonnet. Judgment, prose, explainers, synthesizers and the hardest changes run on Opus. An Opus or Fable slug becomes Opus, because no default, fallback or routed skill picks Fable here (the **kitimark-mode** skill, Roles). A panel that pairs a Claude model with another vendor's model, such as Gemini or Grok, pairs Opus with Sonnet. A seat that must run on "another vendor's model" runs on whichever of Opus and Sonnet the other side did not use. Agreement between Opus and Sonnet is weaker evidence than agreement across vendors. Each spawn starts at the effort its role names, or at xhigh when no role names one. Raise it one step, to max, for the hardest or subtlest work. Lower it one step for judgment and two or more steps for routine work. Fast mode has no counterpart and is dropped. On a host that offers neither model: Inherit the parent model, or the host's default.
- **No model rule.** Ignore the per-role model rule that `setup-pstack` writes, and never run `setup-pstack`. Its lines would override the role table.
- **Agents.** Spawn mitos-poteto-agent where pstack names poteto-agent, and mitos-comment-sicko where it names comment-sicko. When the host cannot find a mitos agent type, as for a type added during the session, spawn a general-purpose agent whose brief starts with the agent file's body, and say so.
- **Cloud agents** become subagents in their own worktree. An isolated worktree starts from the default branch, so the brief names the commit to check out first. The Cursor agent store and the Project tracker become a directory outside every worktree that the root names in each brief.
- **GitHub.** Origin, Graphite and Cursor's built-in PR tool become `gh`, the GitHub MCP tools, or the REST routes in **Forge** (`references/forge.md` of the **mitos-poteto-mode** skill). Open a PR only with `.claude/scripts/open-pr.sh`.
- **Bundled tools.** Cursor's `/loop` becomes the `/loop` skill that ships with Claude Code; a wait on GitHub follows the **kitimark-mode** Watchers instead. `create-skill` becomes the `skill-creator` skill, or direct authoring that copies the shape of the skills already in this repository. `/visualize` becomes a Mermaid diagram, or a Mermaid chart (`xychart-beta` or `pie`) for numbers. `deslop` from `cursor-team-kit` becomes the slop strip, and `control-ui` and `control-cli` become a control skill; both are defined in the **mitos-poteto-mode** skill.
- **Not used here.** The `watch-pr` script and `scripts/bootstrap.ts` of poteto-mode (they run `bun install` at first use); Babysit and Shipping read the same facts through **Forge**. The Worktree cleanup playbook and `worktree-audit.sh` (they read Cursor transcripts and Origin, and half of the work is simulator cleanup).
- **Catch-ups and questions.** The user catches up on GitHub, in the items assigned to them and the milestones, as the **kitimark-mode** skill says, not in chat. A pstack step that asks the user follows the **kitimark-mode** Decide, don't ask rules.
- **Fixing a pstack skill.** A finding about a pstack skill becomes an edit to its mitos wrapper, a new wrapper when it has none, or an upstream report. Moving the pin is `.claude/scripts/sync-pstack.sh <commit>`.
