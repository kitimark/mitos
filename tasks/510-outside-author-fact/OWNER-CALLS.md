# Owner calls for #510

These are the calls that stay with the owner under "What stays with the user". Agents decide
everything else. The task file, [`../510-outside-author-fact.md`](../510-outside-author-fact.md),
records each of those decisions and its reason under "Agent decisions, with reasons". No pull
request in this plan needs `spec-approved`, because none touches `core/`, `statements.lock` or
`models.lock`.

Each call has a recommended default. Where you say nothing, the default stands and the work goes
on.

## 1. Merge PR 1, then PR 2

**Why it is yours.** PR 1 touches `gate/` (trust infrastructure) and `.claude/hooks/` (agent
rules). PR 2 touches `.claude/skills/` and `docs/process.md` (agent rules).

**Recommended default.** Merge PR 1 once it has the passing verdicts that Verdicts requires for
trust-critical work, and a green `gate`. Merge PR 2 only after PR 1. Before PR 1,
main cannot decode an entry without an author, so the root could not follow PR 2's rule.

**What merging PR 1 accepts:**

- An Antigravity pull request lands only when its claim names a model. This is stricter than the
  #470 and #504 records, which had no model.
- Each outside push is followed by one claim comment. Each comment starts the `land.yml` and
  `land-protection.yml` runs, as every owner-login comment does.
- A pull request opened with your own token and no app (`performed_via_github_app: null`) holds.
  There are none of these today.

**If you do nothing.** Nothing changes on `main`. Outside pull requests still need the root's
hand-written author. Agents still build and verify PR 1 and PR 2, and each waits for your merge
with a catch-up.

## 2. Does Antigravity run only Google's models here?

**Why it is yours.** This is a fact about your Antigravity settings, outside the repository.

**Recommended default.** Treat it as able to run other vendors' models, as the design does. Its
claim then names a model, and a Claude model is refused. If you confirm Google's models only and want its
claims to leave the model out, an agent changes one row (`.harness` to `.vendor`), and the
`google` provider independence then applies, as it does for Codex.

**If you say nothing.** The default stands. PR 1 builds Antigravity as a harness, and its claims
name a model.

## 3. Pin the outside agents' models for this repository

**Why it is yours.** Cursor's and Antigravity's model settings are outside the repository.

**Recommended default.** Set Cursor and Antigravity to non-Claude models for this repository,
and have them report the exact model id. The gate already refuses an honestly reported Claude
model. Pinning closes the gap it cannot see: a Claude model reported under another name.

**If you leave them open.** A pull request that reports a Claude model holds, which is honest
and fails closed. A misreported one is not caught by code.

## 4. Keep the apps and their triggers limited to you

**Why it is yours.** GitHub App installations and each app's trigger settings are GitHub and
vendor settings.

**Recommended default.** Keep `chatgpt-codex-connector`, `cursor` and `antigravity-for-github`
installed only for this repository, under your account. Let only you start them. Whoever can make
`cursor[bot]` push and comment can make claims as Cursor. The identity is still true, but the
work follows whoever triggered it.

**If you say nothing.** The installations stay as they are today, and the design does not change.
A claim still names the app that posted it, whoever triggered the app.

## 5. Start the proof run

**Why it is yours.** You hand work to the outside agents, and each run costs money.

**Recommended default.** Once PR 1 and PR 2 have merged, start Codex on the row the root names.
The task file says why Codex goes first and how the root picks the row ("Agent decisions, with
reasons"). The root then publishes only the verdicts and lands the pull request through `/land`.
It reports the landing on #179, which is #510's "Done when".

**If you say nothing.** The next outside pull request that you start for any task is the proof
run. Until then, the last line of #510's "Done when" stays open, and no other work waits on it.
