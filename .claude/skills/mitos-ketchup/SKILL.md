---
name: mitos-ketchup
description: "Catch the user up on what changed since their last message, with every item waiting on them: the pstack ketchup skill with this repository's changes. Use for /mitos-ketchup."
disable-model-invocation: true
---

# mitos ketchup

Read the **mitos-pstack** skill. Then read the pstack **ketchup** skill, `.claude/skills/pstack/skills/ketchup/SKILL.md` in Claude Code or `.agents/skills/ketchup/SKILL.md` elsewhere, and follow it with the changes below.

## Changes

- **Action items.** Include an item raised before the user's last message only after you check again that only the user can take it now.
- **Visuals.** `/visualize` becomes a Mermaid diagram, or a Mermaid chart (`xychart-beta` or `pie`) for numbers.
- **Where.** Under the **kitimark-mode** skill a catch-up goes on the GitHub issue or PR it is about, in the form its `references/root.md` gives, not only in chat.
