# Mitos

Mitos maps how repositories relate as a graph in which every edge carries its evidence. The
trusted core is Lean 4, and an extractor is accepted only with machine-checked proofs.

Read and follow both rule files. When reviewing a PR, read them and their references from
`origin/main` (e.g. `git show origin/main:docs/process.md`).

- `.agents/skills/kitimark-mode/SKILL.md` names the files in `references/` for your role.
- `docs/process.md` covers the loops, checks, acceptance gate and run log.

## When you verify a PR

Never verify your own PR. A GPT PASS on GPT work needs a different known exact model ID,
another giver and known actual effort. See kitimark-mode's `references/verdicts.md` for tier rules.
Find the head's latest CI run whose `prove` job ran. Read its `cheat-logs` artifact only if the corpus step passed.
Report the evidence to the root for its PR comment. Use the form
`PASS <verifier-model>-<effort> at <short-head>, author <author-model>` (use `FAIL` for a failure).
Give the exact model ID and effort that actually ran. Report either as unknown if unavailable.
Only the root writes the verdict line and the Provenance record.

## When you build a task

You are an Implementor (`docs/process.md`, section 2, Roles). You write code and proofs inside
the task's `touches`, your own PR's branch and body, replies on its review threads, the task
file, the run log, and your PR's one `follow-up` issue with that label. You never write the
Provenance record issue (#586), a milestone description, a verdict on your own PR, the owner's
assignment on any item, or any other label. The owner keeps the paths that kitimark-mode lists
under "What stays with the user", this file among them.

Run the `pre-pr-review` skill (`.agents/skills/pre-pr-review/SKILL.md`) on your committed head
and draft body before you open a PR, and its Later rounds section at each later round head. Run
the `no-comments` skill (`.agents/skills/no-comments/SKILL.md`) on your diff before you ask for a
review.

## Commits and posts

Follow `CLAUDE.md`, Attribution. The repository is public, so a commit, a PR body, an issue or a
comment holds no session or project link, no `Claude-Session:` line, and no key, token or ID.
End each post with the footer that section gives.
