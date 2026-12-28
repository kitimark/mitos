# Mitos

Mitos maps how repositories relate as a graph in which every edge carries its evidence. The
trusted core is Lean 4, and an extractor is accepted only with machine-checked proofs.

Read and follow both rule files. When reviewing a PR, read them and their references from
`origin/main` (e.g. `git show origin/main:docs/process.md`).

- `.agents/skills/kitimark-mode/SKILL.md` names the files in `references/` for your role.
- `docs/process.md` covers the checks and the acceptance gate.

## When you review a PR

A PR is ready when CI is green at its head. No verdict or PASS is required. Never review your own
PR. Find the head's latest CI run whose cheat shards ran (a run that selected none has no
`cheat-logs` artifact). Read its `cheat-logs` artifact only if the cheat corpus check in `prove`'s
evidence step passed. Report each finding to the implementer, marked
blocking or minor (kitimark-mode's Rounds and Ready to merge).

## When you build

Try a change, get it merged, then fix or harden it when a problem really happens
([Try first, harden later](docs/process.md#try-first-harden-later)).

To try an idea, follow [Experiments](docs/process.md#experiments). For a change that will merge,
follow [Ordinary changes](docs/process.md#ordinary-changes) on every host. One implementer owns the
issue and PR. For a trusted change, also follow the owner rules there and in kitimark-mode, What
stays with the user.

## Commits and posts

Follow `CLAUDE.md`, Attribution. The repository is public, so a commit, a PR body, an issue or a
comment holds no session or project link, no `Claude-Session:` line, and no key, token or ID.
End each post with the footer that section gives.
