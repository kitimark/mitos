---
name: kitimark-mode
description: "How to work in Mitos. Use for kitimark-mode and repository work."
---

# kitimark mode

Follow [Ordinary changes](../../../docs/process.md#ordinary-changes) across hosts. This skill
and `docs/process.md` take precedence over playbooks. One implementer may do the work directly.
For PRs read `references/pr-owner.md`, for stacks also read `references/stacks.md`, and for
coordinating multiple PRs or owner decisions see `references/root.md`. Review from the rules
on `origin/main`. Never enable auto-merge, and never post a merge command.

## Roles

Choose help for a specific risk. Give helpers the scope, starting revision and checks, isolate
concurrent edits and share a build budget. Keep the responsible implementer on failures.
Independent review of models remains required. Never review your own PR as a verifier.

## Rounds

- **Blocking only.** A round fixes only blocking findings, everywhere, playbooks included. A
  finding blocks when a run at the head or a line of the diff shows it: a cheat the gate accepts,
  a wrong result, a red check, a security check added or restored without the cheat case that
  pins it (`docs/process.md`, Security fixes), or a doc line the PR made wrong. A new or changed decision function with no theorem or property test, and no line saying it is
  glue, also blocks (`docs/process.md`, Libraries). A check, cheat
  case, theorem or `expect` line that the diff removes or weakens also blocks. Examples are a
  deleted case, `reject@N` relaxed to `reject`, or a check that a conflict resolution drops. These
  block because weakening one is a spec change for the user. A
  confidential key, token or ID in the diff or a post also blocks, and Catching the user up (`references/root.md`) rules
  those out. A problem that `main` already has blocks only if the PR copies it, newly reaches it
  or is meant to fix it. Everything else is minor. A PR that adds a check states its threat model
  in its body before its first review, with a closed list of what is in scope and what is out of
  scope. A list written or widened after a bypass turns up does not count. Only another way past
  the added check, in a class the list rules out, is minor, and its reply quotes the list. Every
  other kind of blocking finding above still blocks, such as a cheat that `main` rejects and the
  head accepts. #153 ran 30 commits because each bot round found one more bash spelling of the
  same call, and each one was fixed as blocking.
- A line of a design, such as a task file's Design block, blocks when it would make the builder
  ship a red check, a wrong result, a hole inside the in-scope list of the file's own
  `threat_model:`, or a check, cheat case, theorem or `expect` line removed or weakened. It also
  blocks when it is a doc line the PR made wrong or holds a confidential key, token or ID. Every
  other finding on a design is minor. A threat model written or changed after a finding turns up
  does not count for that finding.
- For ordinary and outside PRs follow the scope and follow-up rules in `docs/process.md`.
  Keep fixes tied to acceptance cases and blocking findings, for as many iterations as needed.

## Ready to merge

- A PR is ready when CI is green at its head: `gate` and every other required check, with every
  review thread answered. Ordinary work never asks for a verdict, a PASS, a reviewer of a given model
  or effort, or a claim of which model wrote the code. The machine checks stay in CI: the kernel,
  no `sorry`, the standard axioms, the comparator, the lint and the sandbox, the imports table,
  the locks, `spec-approved` and the cheat corpus (`docs/process.md`, What runs where). Who
  merges is in What stays with the user.
- The root may spawn a verifier (see Roles) when it judges a second look useful, such as on a
  subtle proof or a security fix. Nothing waits on it. The verifier reads the diff and the CI
  evidence at the head and reports each finding to the root, marked blocking or minor (see
  Rounds). It does not rerun the whole cheat corpus: it reads the `cheat-logs` artifact of the
  latest `ci` run at the head whose cheat shards ran, and runs only the cases the change adds or
  edits (`lake exe mitos-gate cheats <case>...`). Return blocking findings to the implementer.
- The owner merges the PRs that What stays with the user keeps for them, on GitHub, by hand or
  with a plain `/land` comment. Never enable auto-merge, and never post a merge command. A PR
  owner that `docs/process.md` lets merge a PR uses a rebase merge pinned to the head that CI
  passed. Otherwise the root stops at merge-ready. Stacked PRs also follow **Stacks**
  (`references/stacks.md`).

## Stacks

This section is in `references/stacks.md`.

## Working rules

- A foreground Bash command times out at 600000 ms, and a background one at 7200000 ms (2 hours)
  at most. Coordinators may monitor long waits (see `references/root.md`, Watchers). A wait inside an agent
  is a bounded foreground call (`timeout 590 bash -c 'until <check>; do sleep 60; done'`), never
  one longer command.
- Each agent names its scratch folders so that no other agent can pick the same name, for example
  with a prefix unique to that agent. Two verifiers once overwrote each other's folders.
- All agents share one machine with no swap. A brief that lets an agent build Lean states its
  build budget: one heavy build at a time across all agents, a timeout on each build, and
  proof-search caps. A test script that starts `lake build` counts as a build. A brief whose job
  needs no build tells the agent not to build. A runaway mutant build came right before the
  container went down for 73 minutes (#183).

## Done means verified

- The checks pass locally and in CI, and a small concrete run shows the behaviour. Report
  numbers and results, not "should work".
- A cost number that decides a design states its run count, its spread and the flags it ran
  with, such as `--paranoid`. A number from one run says so. A token number that decides process
  names its quantity. It sums output and cache-read tokens over every call, from the agents'
  journals. #223 tracks a script for that sum.
- A script that calls GitHub or another external API needs proof from a real run against that
  API, such as a `workflow_dispatch` run, or from a verifier told to break its API calls. A local
  stand-in such as a scratch git remote proves only the git steps.

## Lean first

- New logic goes in Lean with proved statements. Use fixtures or tests only for what cannot be
  stated as a theorem.
- A decision (a verdict, a plan, a schedule, a partition, a merge, a parse) in `gate/`, `eval/`,
  `run/` or a model is a pure function with a theorem about it, proved against a library's model
  where one fits (`docs/process.md`, Libraries). The IO driver around it stays thin. A task row's
  Done-when lists the theorem about the shipped code beside its `reuse:` lemmas, in a `verified:`
  line.
- When you are stuck on a proof, follow the escalation order in `docs/process.md`. If the statement looks
  false, write the counterexample and open a spec PR. Do not bend the implementation.
- A file under `eval/cheats/` may contain `sorry` or `admit` when that is the attack its `expect`
  file says the gate rejects.

## What stays with the user

For the paths in the first three bullets, the user keeps the approval: the `spec-approved` label
where one is needed, and the merge, except the issue-link PRs the merge bullet below names. Agents
start, build and verify work on those paths without asking first, except a step that Outside the
repo keeps.

- **Spec approval.** The `spec-approved` label stays with the user. PRs that change
  `statements.lock`, `models.lock`, `core/Mitos/Core.lean`, `core/Mitos/Core/`, `core/Challenge/`
  or `core/comparator.json` need it. Everything in `core/Mitos/Core/` is spec, even a change the
  lock does not show. Never add the label, and never route around it (moving statements out of
  the lock, editing the CI check).
- **Trust infrastructure.** `gate/`, `gate-test/`, `eval/cheats/`, `.github/`, the root
  `lean-toolchain` and `lakefile.toml`, `core/lakefile.toml`, the root `lake-manifest.json`, and
  `core/lake-manifest.json`, which pin what the root build and `lake check` resolve. They decide
  what CI checks and what the gate trusts.
- **Agent rules and plans.** `docs/process.md`, `CLAUDE.md`, `AGENTS.md`, `.claude/`, `.cursor/`
  and `plan/`.
- The user merges every PR that needs `spec-approved` or touches a path in the first three
  bullets above. The exception is a PR whose only change to those paths is issue links in the
  Issue column of a `plan/phase-N.md`, such as `[#31](https://github.com/kitimark/mitos/issues/31)`.
  Status updates to a task's own row were the exception in the same way before that column
  replaced Status. Any other text in a cell, or any other column, is outside the exception. The
  PRs the user merges stop at green, assigned to the user, with a catch-up. Agents
  merge the exception PRs. This is the one list of paths the user keeps. Other files point here.
- `.github/CODEOWNERS` is wider on purpose. It also names all of `core/` and
  `examples/acme/Models/`, so GitHub shows the user those PRs. The spec inside them needs
  `spec-approved`, and agents merge the rest. `plan/` has no trusted code, so CODEOWNERS leaves it
  out.
- **Outside the repo.** GitHub settings, branch protection, environment network access, pinning
  an issue, anything that sends messages or costs money. Automation that multiplies pushes, such
  as a bot that rebases every open PR on each merge, costs money too. Each push starts CI, so a
  proposal for such automation lists what one push triggers.

## Catching the user up

This section is in `references/root.md`.

## Research

This section is in `references/root.md`.
