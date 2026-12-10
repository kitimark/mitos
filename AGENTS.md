# Mitos

Mitos maps how repositories relate as a graph in which every edge carries its evidence. The
trusted core is Lean 4, and an extractor is accepted only with machine-checked proofs.

Read and follow both rule files. When reviewing a PR, read them and their references from
`origin/main` (e.g. `git show origin/main:docs/process.md`).

- `.agents/skills/kitimark-mode/SKILL.md` names the files in `references/` for your role.
- `docs/process.md` covers the loops, checks, acceptance gate and run log.

## When you review a PR

A PR is ready when CI is green at its head. No verdict or PASS is required. Never review your own
PR. Find the head's latest CI run whose cheat shards ran (a run that selected none has no
`cheat-logs` artifact). Read its `cheat-logs` artifact only if the cheat corpus check in `prove`'s
evidence step passed. Report each finding to the root, marked
blocking or minor (kitimark-mode's Rounds and Ready to merge).

## When you build a task

You are an Implementor (`docs/process.md`, section 2, Roles). You write code and proofs inside
the task's `touches`, your own PR's branch and body, replies on its review threads, the task
file, the run log, and your PR's one `follow-up` issue with that label. You never write a
milestone description, the owner's assignment on any item, or any other label. The owner keeps the paths that kitimark-mode lists
under "What stays with the user", this file among them.

Run the `pre-pr-review` skill (`.agents/skills/pre-pr-review/SKILL.md`) on your committed head
and draft body before you open a PR, and its Later rounds section at each later round head. Run
the `mitos-no-comments` skill (`.agents/skills/mitos-no-comments/SKILL.md`) on your diff before you ask for a
review.

## Commits and posts

Follow `CLAUDE.md`, Attribution. The repository is public, so a commit, a PR body, an issue or a
comment holds no session or project link, no `Claude-Session:` line, and no key, token or ID.
End each post with the footer that section gives.
