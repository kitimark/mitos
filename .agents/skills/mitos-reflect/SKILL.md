---
name: mitos-reflect
description: "Mine the session for durable learnings and route each to an edit on a skill: the pstack reflect skill with this repository's transcript helper and the kitimark-mode rules for applying edits. Use for /mitos-reflect, or when the user says reflect."
disable-model-invocation: true
---

# mitos reflect

Read the **mitos-pstack** skill. Then read the pstack **reflect** skill, `.claude/skills/pstack/skills/reflect/SKILL.md` in Claude Code or `.agents/skills/reflect/SKILL.md` elsewhere, and follow it with the changes below.

## Changes

- **The user's own words.** To read what the user said, run `.claude/skills/mitos-reflect/scripts/user-turns.sh <transcript> [since]`. It prints the user's own turns and leaves out tool results, task notifications, messages from other sessions and local command output, which a plain filter on `"type": "user"` counts as the user's words.
- **Failure cause.** For each finding, say why the existing rule or tool did not prevent it. It was not loaded (the session ran on rules older than the repository's, or never read the file), overridden (a system reminder or another instruction won), abandoned (the agent stopped using a lever it had), missing, or misapplied (loaded, in force and in use, but followed wrongly). A not-loaded or abandoned rule routes to a backlog item for a structural fix that makes the rule reach the agent or keeps the lever in use, not to a plain rejection. An overridden rule routes to the instruction that should win. A missing rule is a new edit. A misapplied rule is already covered, or a wording or placement edit when its guidance is buried or weak.
- **Destinations.** A finding about a pstack skill routes to its mitos wrapper, or a new wrapper, never to a vendored file (**mitos-pstack**). Edits use the `skill-creator` skill when it is installed, and otherwise follow the structure of the skills already in `.claude/skills/`.
- **Applying under kitimark-mode.** The skills are this repository's files, so the parent hands every accepted row to one PR owner, which edits on a branch and opens one rules PR. The user's review and merge of that PR is the approval, and the user strikes a row they reject in review; no agent merges it. A row whose destination is outside this repository, such as a personal skills folder, still waits for explicit approval. Each backlog item the user approves becomes an issue here labelled `process`, naming its target path, the cause it fixes and its owner. The parent files them and links them in the reply.
