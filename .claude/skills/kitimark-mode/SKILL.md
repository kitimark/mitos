---
name: kitimark-mode
description: "How to work in Mitos. Use for kitimark-mode and repository work."
---

# kitimark mode

Follow [Ordinary changes](../../../docs/process.md#ordinary-changes) across hosts. This skill
and `docs/process.md` take precedence over playbooks. One implementer may do the work directly.
For PRs read `references/pr-owner.md`, for stacks also read `references/stacks.md`, and for
coordinating multiple PRs or owner decisions see `references/root.md`. Review from the rules
on `origin/main`. Agents must never enable auto-merge and never post a merge command. Only the trusted
Land workflow may enable GitHub auto-merge, for a standalone PR after the owner's `/land`.

## Roles

Choose help for a specific risk. Give helpers the scope, starting revision and checks, isolate
concurrent edits. Keep the responsible implementer on failures.
Use Fable only by explicit owner request. Independent review of models remains required, by another
agent in the same session (`docs/process.md`, Trusted changes). Never review your own PR as a verifier.

## Rounds

- **Blocking only.** A round fixes only blocking findings, everywhere, playbooks included. A finding
  blocks when a run at the head or a line of the diff shows it: a cheat the gate accepts, a wrong
  result, a red check, a security check added to or restored on the acceptance path without the
  cheat case that pins it (`docs/process.md`, Security fixes), or a doc line the PR made wrong. A
  new or changed decision function with no theorem or property test, and no line saying it is glue,
  also blocks (`docs/process.md`, Libraries). A check on the acceptance path that the diff removes
  or weakens also blocks. Examples are a deleted case, `reject@N` relaxed to `reject`, or such a
  check that a conflict resolution drops. These block because weakening one is a spec change for the
  user. A confidential key, token or ID in the diff or a post also blocks, and Handing over to the
  owner (`references/root.md`) rules those out. A problem that `main` already has blocks only if the
  PR copies it, newly reaches it or is meant to fix it. Everything else is minor. A PR that adds a
  check to the acceptance path states its threat model in its body before its first review, with a
  closed list of what is in scope and what is out of scope. A list written or widened after a bypass
  turns up does not count. Only another way past the added check, in a class the list rules out, is
  minor, and its reply quotes the list. Every other kind of blocking finding above still blocks,
  such as a cheat that `main` rejects and the head accepts. #153 ran 30 commits because each bot
  round found one more bash spelling of the same call, and each one was fixed as blocking.
- **The acceptance path** is what decides whether a plugin, a model or a core proof is accepted. A
  check that may be on it counts as on it. It holds:
  - gates 0 to 7 and the tests of the gate, with the sandbox, the comparator and the kernels;
  - `Mitos.Core`, the core contract and its mutant cases;
  - the models, with their golden files, their corpora and the oracles that write those;
  - every theorem, cheat case and `expect` line;
  - the pins and the vendored code that the gate builds with;
  - the part of CI that selects and runs these checks and turns `gate` red when one fails or is
    missing, and what keeps a PR from merging without a green `gate` or, on a path the user
    keeps, without the user.
- **Off the acceptance path**, such as the benchmark, the scorecard, reports, `tools/` and the
  scripts that nothing above uses, add a check only after the problem it catches has happened. The
  PR body names where, such as a run or an issue. Drop a finding that asks for a check against a
  problem that has not happened, and file no follow-up for it. Removing or weakening a check there
  does not block; the PR body says what went. A test of behaviour that the PR adds or changes is not
  such a check, and `docs/process.md` still asks for it.
- A line of a design, such as one in an issue or a PR body, blocks when it would make the builder
  ship a red check, a wrong result, a hole inside the in-scope list of the design's own threat
  model, or a check on the acceptance path removed or weakened. It also blocks when it is a doc line
  the PR made wrong or holds a confidential key, token or ID. Every other finding on a design is
  minor. A threat model written or changed after a finding turns up does not count for that finding.
- For ordinary and outside PRs follow the scope and follow-up rules in `docs/process.md`.
  Keep fixes tied to acceptance cases and blocking findings, for as many iterations as needed.

## Ready to merge

- A PR is ready when CI is green at its head: `gate` and every other required check, with every
  review thread answered. Ordinary work never asks for a verdict, a PASS, a reviewer of a given model
  or effort, or a claim of which model wrote the code. The machine checks stay in CI: the kernel,
  no `sorry`, the standard axioms, the comparator, the lint and the sandbox, the imports table,
  the package manifests and the cheat corpus (`docs/process.md`, What runs where). Who
  merges is in What stays with the user.
- The implementer or coordinator may ask a verifier for a second look, such as on a
  subtle proof or a security fix. The verifier reads the diff and CI evidence at the head
  and reports findings to the implementer as blocking or minor (see Rounds). Instead of rerunning
  the whole cheat corpus, read the `cheat-logs` artifact of the latest `ci` run at the head
  whose cheat shards ran. Run only the cases the change adds or edits
  (`lake exe mitos-gate cheats <case>...`). Return blocking findings to the implementer.
- The owner merges the PRs that What stays with the user keeps for them, on GitHub, by hand or
  with a plain `/land` comment. Leave auto-merge to Land and merge commands to the owner. Follow
  `docs/process.md` for the merge method and checked head. Otherwise the root stops at merge-ready.
  Stacked PRs also follow **Stacks**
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

## Done means verified

- For Lean performance work, use [principle-optimize-lean](../principle-optimize-lean/SKILL.md)
  to profile the slow path and check that the same work still runs.
- The directly related checks pass locally and every check passes in CI, and a small concrete
  run shows the behaviour. Report numbers and results, not "should work".
- A cost number that decides a design states its run count, its spread and the flags it ran
  with, such as `--paranoid`. A number from one run says so. A token number that decides process
  names its quantity and source.
- A script that calls GitHub or another external API needs proof from a real run against that
  API, such as a `workflow_dispatch` run, or from a verifier told to break its API calls. A local
  stand-in such as a scratch git remote proves only the git steps.

## Lean first

- New logic goes in Lean with proved statements. Use fixtures or tests only for what cannot be
  stated as a theorem.
- A decision (a verdict, a plan, a schedule, a partition, a merge, a parse) in `gate/`, `eval/`,
  `run/` or a model is a pure function with a theorem about it, proved against a library's model
  where one fits (`docs/process.md`, Libraries). The IO driver around it stays thin.
- When you are stuck on a proof, follow the escalation order in `docs/process.md`. If the statement looks
  false, write the counterexample and open a spec PR. Do not bend the implementation.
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
