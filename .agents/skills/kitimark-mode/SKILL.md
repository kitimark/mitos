---
name: kitimark-mode
description: "How to work in Mitos. Use for kitimark-mode and repository work."
---

# kitimark mode

Mitos is experimental: try a change, get it merged, then fix or harden it when a problem really happens
([Try first, harden later](../../../docs/process.md#try-first-harden-later)).

To try an idea, follow [Experiments](../../../docs/process.md#experiments). It names the few rules
that hold there, and the rest of this skill starts when you bring a result to `main`. For a change
that will merge, follow
[Ordinary changes](../../../docs/process.md#ordinary-changes) across hosts. This skill
and `docs/process.md` take precedence over playbooks. One implementer may do the work directly.
For PRs read `references/pr-owner.md`, for stacks also read `references/stacks.md`, and for
coordinating multiple PRs or owner decisions see `references/root.md`. Review from the rules
on `origin/main`.

## Roles

Choose help for a specific risk. Give helpers the scope, starting revision and checks, isolate
concurrent edits. Keep the responsible implementer on failures.
Use Fable only by explicit owner request. Independent review of models remains required, by another
agent in the same session (`docs/process.md`, Trusted changes). Never review your own PR as a verifier.

## Rounds

- **What blocks.** A round fixes only blocking findings, playbooks included. A change to what decides
  acceptance (the first three points below) gets as many rounds as that takes, and any other change
  needs no review and gets at most one. A finding blocks when a run at the head or a line of the diff
  shows one of these:
  - something wrong gets accepted: the gate accepts a plugin, model or proof that it refuses on
    `main`, or `gate` can be green while an acceptance check is skipped or fails;
  - the diff removes or weakens a gate, a cheat, mutant or corpus case, an `expect` line, an oracle, a
    pin of Lean, a library or vendored code, a statement in core, the contract or a model, or a
    theorem about what a scan or a query answers, also by a conflict resolution. That is a spec
    change, so it is the user's to ask for, or to land from a PR that does nothing else
    (`docs/process.md`, Trusted changes);
  - a new check in the gate has no cheat case that pins it (`docs/process.md`, Security fixes);
  - a wrong result, a red check, or a doc line that the PR made wrong;
  - a new or changed decision lacks the theorem or test it needs (Lean first);
  - a confidential key, token or ID in the diff or a post.
- **Everything else is minor.** So is a problem that `main` already has, unless the PR copies it,
  newly reaches it or is meant to fix it.
- **Any other check** may go or be weakened, and the PR body says what went. Never remove one because
  it went red, or one that a decision changed in the PR still needs. Add one only after the problem it
  catches has happened, and name where. Drop a finding that asks for a check against a problem that
  has not happened, and file no follow-up for it.
- **A finding on a design** is advice, unless the design would make the gate accept something wrong
  or holds a key, token or ID.

## Ready to merge

- A PR is ready when CI is green at its head: `gate` and every other required check, with every
  review thread answered. Until the owner can land it, it stays a draft on GitHub
  (`references/pr-owner.md`, Draft until it can land).
  Ordinary work never asks for a verdict, a PASS, a reviewer of a given model
  or effort, or a claim of which model wrote the code. The machine checks stay in CI: the kernel,
  no `sorry`, the standard axioms, the comparator, the lint and the sandbox, the imports table,
  the package manifests and the cheat corpus (`docs/process.md`, What runs where). Who
  merges is in What stays with the user.
- Ask for a second look where it helps, such as on a subtle proof or a security fix. The verifier
  reads the diff and the CI evidence at the head and reports findings as blocking or minor. Read the
  `cheat-logs` artifact of the latest `ci` run at the head whose cheat shards ran, and run only the
  cases that the change adds or edits (`lake exe mitos-gate cheats <case>...`).
- Agents squash-merge ordinary PRs. The owner merges the ones that What stays with the user keeps.
  An agent never posts a merge command and never enables auto-merge (`docs/land.md`).

## Stacks

This section is in `references/stacks.md`.

## Working rules

- A foreground Bash command times out at 600000 ms, and a background one at 7200000 ms (2 hours)
  at most. Coordinators may monitor long waits (see `references/root.md`, Watchers). A wait inside an agent
  is a bounded foreground call (`timeout 590 bash -c 'until <check>; do sleep 60; done'`), never
  one longer command.
- Before you change a definition that others use, ask `mitos uses <name>`. In the cloud it gets ready for
  `cli/` by itself (`.claude/scripts/mitos-ready.sh wait`), and another Lean package has to be built first. For
  plain text use `grep`. The build and the tests decide, not `mitos`. Say in two or three lines of the PR
  body what you asked, whether it was right and what was missing. A wrong answer becomes an issue or a case
  in `eval/coverage/`. After ten PRs with such lines somebody counts them, and this rule goes if agents do
  not use `mitos` or it changes nothing.
- Each agent names its scratch folders so that no other agent can pick the same name, for example
  with a prefix unique to that agent. Two verifiers once overwrote each other's folders.

## Done means verified

- For Lean performance work, use [principle-optimize-lean](../principle-optimize-lean/SKILL.md)
  to profile the slow path and check that the same work still runs.
- The directly related checks pass locally and every check passes in CI, and a small concrete
  run shows the behaviour. Report numbers and results, not "should work".
- A cost number says how many runs it comes from. One run is enough for a change that is easy to undo.
- A script that calls GitHub or another external API gets one real run where that changes nothing for
  others. Otherwise the PR says that it was not tried, and its first run on `main` is the test. A script
  that decides what merges or which checks run still needs a real run, or a verifier who breaks its calls.

## Lean first

- A new decision (a verdict, a plan, a schedule, a partition, a merge, a parse) in `core/`, `gate/`,
  `eval/mutants/` or a model is a pure Lean function with a theorem or a property test, proved
  against a library's model where one fits (`docs/process.md`, Libraries). The IO driver around it
  stays thin. Elsewhere, such as `tools/`, `eval/score/` and scripts, an ordinary test is enough.
- When you are stuck on a proof, follow the escalation order in `docs/process.md`. If the statement
  looks false, write the counterexample and open a spec PR. Do not bend the implementation.
- A file under `eval/cheats/` may contain `sorry` or `admit` when that is the attack its `expect`
  file says the gate rejects.

## What stays with the user

Agents may start, build and verify changes to these paths, but hand the green PR to the
owner instead of merging it themselves. This is a rule for agents, not an extra GitHub approval gate.

- **Spec paths.** `core/Mitos/Core.lean`, `core/Mitos/Core/`,
  `gate/MitosGate/CoreContract.lean` and `examples/acme/Models/`. Everything in `core/Mitos/Core/` is spec,
  and so is every model file and corpus.
- **Trust infrastructure.** `gate/`, `gate-test/`, `eval/cheats/`, `.github/`, the root
  `lean-toolchain` and `lakefile.toml`, `core/lakefile.toml`, the root `lake-manifest.json`, and
  `core/lake-manifest.json`, which pin what the root build and `lake check` resolve. Also
  `core/MitosTable.lean` and `core/MitosProtocol/`, which are built into `mitos-gate`. They decide
  what CI checks and what the gate trusts.
- **Agent rules and plans.** `docs/process.md`, `CLAUDE.md`, `AGENTS.md`, `.claude/`, `.cursor/`
  and `plan/`.
- The user merges every PR that touches a path in the first three bullets above. Those PRs stop
  at green, with one actionable owner handoff (see `references/root.md`). This is the one list of
  paths the user keeps. Other files point here.
- **Outside the repo.** GitHub settings, branch protection, environment network access, pinning
  an issue, anything that sends messages or costs money. Automation that multiplies pushes, such
  as a bot that rebases every open PR on each merge, costs money too. Each push starts CI, so a
  proposal for such automation lists what one push triggers.

## Handing over to the owner

This section is in `references/root.md`.

## Research

This section is in `references/root.md`.
