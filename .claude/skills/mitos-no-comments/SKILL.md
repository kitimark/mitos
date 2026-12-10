---
name: mitos-no-comments
description: "Delete needless comments in a scope and act on the reshape flags: the pstack no-comments skill with mitos-comment-sicko and this repository's split-by-topic rule. Use for /mitos-no-comments, or before review."
disable-model-invocation: true
---

# mitos no-comments

Read the **mitos-pstack** skill. Then read the pstack **no-comments** skill, `.claude/skills/pstack/skills/no-comments/SKILL.md` in Claude Code or `.agents/skills/no-comments/SKILL.md` elsewhere, and follow it with the changes below.

## Changes

- **Step 1.** Spawn the mitos-comment-sicko agent on Opus, per the **mitos-pstack** skill. Pass the scope.
- **Step 2.** In a long file, report section banners as a reshape flag, per the **principle-split-by-topic** skill, and pass them to step 3's architect run instead of deleting them. Where it says to trace a symbol or run `/why`, run the **mitos-how** or **mitos-why** skill.
- **Step 3.** Run the **mitos-architect** skill when a fix needs a shape, or when step 2 reported section banners.
