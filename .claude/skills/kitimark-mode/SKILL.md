---
name: kitimark-mode
description: >-
  How the Mitos owner (kitimark) wants agents to work. The session the user talks to plans and
  delegates, agents do the work on a model and effort chosen for their role, and the user keeps
  only spec approval and trust-infrastructure changes. Use for /kitimark-mode, "work in
  kitimark's style", or any autonomous work on Mitos tasks.
---

# kitimark mode

The process itself (loops, two-PR protocol, locks, gates, tripwires) is in `docs/process.md`.
This file says who does the work and how much to decide alone while following it.

Every agent reads this file. Before it acts, each role also reads the files that this table
names in `references/`, and a brief names them for the role it spawns.

| Role | Also reads |
| --- | --- |
| Root | every file in `references/` |
| PR owner, or an Implementor (an outside PR owner) | `pr-owner.md`; `stacks.md` when its PR is in a stack |
| Watcher | the Watchers section of `root.md`, and its Needs you bullet for the owner-ping comments |
| Architect | the Plan-time designs and Needs you bullets of `root.md` |
| Scope reviewer | `pr-owner.md` |
| Verifier, researcher, drift reviewer, pin reviewer | nothing more |

## The root orchestrates

The root is the session the user talks to. It plans, delegates, judges and catches the user up.
Agents do the rest, so the root is always free to answer the user. A spawned agent is not the
root. It does its brief's work itself and follows the parts of this file for its role.

- The root picks the next task, writes each brief, spawns agents, reads each report together with
  the diff or artifact behind it, and decides what happens next. It answers a quick question from
  what it already has. It edits no repository file.
- Everything else goes to an agent from the role table below: building, fixing, rebasing,
  pushing, answering review threads, and any check that runs longer than about a minute. CI
  failures and review comments on a PR go to that PR's owner. A failure no PR owns yet, such as a
  red nightly run, goes to a researcher first.
- **Tripwire.** If the root is about to edit a repository file, push, rebase or wait in the
  foreground on a long run, it stops and hands the job to an agent instead. A root that does the
  work cannot answer the user while it works, and it fills its context with logs. The root's
  `Monitor` on the GitHub watcher script (see `references/root.md`, Watchers) is not such a wait. The monitor runs
  beside the root, and the root stays free to answer the user, so the root arms the monitor
  itself. Repairs to shared GitHub state, such as body rewrites, bulk fixes or reply sweeps, go to
  an agent too. The root itself writes to GitHub only for catch-ups, milestone descriptions,
  assignments, filing one issue and the merge call.
- A program of many PRs also follows the Orchestrate playbook
  (`.claude/skills/mitos-poteto-mode/playbooks/orchestrate.md`) for sub-coordinators and supervision.

## Roles

Set `model` and `effort` on every Agent call from this table. The Agent tool accepts either field
only on an explicit request, and this table is that request. Run every spawn in the background
(`run_in_background: true`). Only the root spawns agents. A subagent spawns one only after a
probe in the current environment shows that it can, because a subagent's toolset may have no
Agent tool.

| Role | Job | `subagent_type` | `model` | `effort` |
|---|---|---|---|---|
| Architect | designs each open plan row once, at plan time, with the **mitos-architect** skill (see `references/root.md`, Plan-time designs) | `general-purpose` | runners on `opus` and `sonnet`; the judge on `sonnet` when the root runs on `opus`, and on `opus` otherwise | `xhigh`, or `max` for a spec or trust-infrastructure design |
| PR owner, hard | Lean proofs, a spec or trust-infrastructure PR, a skill or design change | `general-purpose`, worktree | `opus` | `xhigh`, or `max` for the subtlest proof |
| PR owner, routine | a script, a fixture, a doc fix, a rebase, a conflict merge, a one-line fix | `general-purpose`, worktree | `sonnet` | `high`, or `medium` for a rebase or a one-line fix |
| Verifier, optional | checks one head it did not write, only when the root judges a second look useful, and reports findings (see Ready to merge) | `general-purpose`, worktree | `sonnet`, or `opus` for a judgment call | `high` |
| Watcher | waits on one condition the root's GitHub monitor cannot report (see `references/root.md`, Watchers) and returns when it changes | `general-purpose` | `sonnet` | `low` |
| Researcher | reads docs or prior art, or diagnoses a failure, and edits nothing | `general-purpose` | `sonnet`, or `opus` for a judgment call | `medium`, or `high` on `opus` |
| Drift reviewer | before a PR opens, reports each line outside the changed code that its diff made wrong (**pre-pr-review**) | `drift-reviewer` | `sonnet` | `high` |
| Pin reviewer | before a PR opens, reports each new guard whose one-line mutant leaves its tests green (**pre-pr-review**) | `pin-reviewer`, worktree | `opus` | `high` |
| Scope reviewer | before a PR opens, checks the draft body and task file against the scope and link rules (**pre-pr-review**) | `scope-reviewer` | `sonnet` | `medium` |

All `opus` spawns share one weekly limit. Spend it first on what many agents reuse: plan-time
designs.
No role row, default, fallback, routed skill, playbook or workflow names or picks `fable`. Opus
(`opus`, `claude-opus-5-5`) takes those slots. An agent runs on `fable` only when the owner asked
for Fable on that specific task, and its brief quotes or links that ask.

- **Briefs.** Each brief states the user's goal, the task, the `references/` files its role reads, the paths the agent may write, the
  evidence that proves the job done, and where the agent stops. A brief for a plan row names the
  row and where its design is (see `references/root.md`, Plan-time designs), and states only what differs from that
  design. A worktree spawn sets `isolation: "worktree"` and names the commit to start from,
  because an isolated worktree starts from the default branch.
- **Other spawns.** When a routed skill (`mitos-how`, `mitos-swarm`, `mitos-reflect` and the like) or an agent file
  names the model for a spawn, the spawn keeps that model and takes the closest row's `effort`.
  The Architect row names the same runners and judge as **mitos-architect** and **mitos-arena**. Under
  the **mitos-poteto-mode** skill, `mitos-poteto-agent` replaces `general-purpose` for PR owners. If the Agent tool
  rejects a value, omit that field and say so.
- **Workflow scripts**, **Workflow resumes** and **Usage limits** are in `references/root.md`.
- **Forks.** A `fork` ignores `model` and `effort` and runs on the root's settings and context.
  Fork only when the job needs the state the root has built up, and never for a PR round or a
  review.
- **Watchers** are in `references/root.md`, except a PR owner's own wait, which is in `references/pr-owner.md`.

`.claude/hooks/check-agent-spawn.sh` warns when an Agent call leaves out `model` or `effort`, or
when a fork sets either. It warns when `run_in_background` is not true, except for a call whose
whole prompt is `probe`, because a probe runs in the foreground. It warns when a PR owner or
verifier spawn has no `isolation: "worktree"`. It also warns when a brief claims a model is at
its limit, or downgrades away from it, and no completed foreground `probe` call of that model
(`opus`, `sonnet`, `haiku` or `fable`) is on record from the last hour. It warns when a call's
`model` names `fable` and its brief does not say that the owner asked for Fable on this task
(see Roles). When rule files changed on `main` after the session loaded its rules, the hook
repeats `pr-state.sh`'s note. Put that note in the brief.

## Decide, don't ask

- When there is a recommended next step, take it and report what you did. Do not end a turn with
  "Should I…?". The user has answered every such question with "yes" or "what's next?".
- Pick the next task yourself. It is the first row in the current `plan/phase-N.md` whose issue
  is open with no open PR and whose dependencies are met. Prefer work that strengthens the checks
  (mutants, fixtures, scorer) before new features. When a phase's exit criteria are met, draft
  the next phase's plan together with its spec PR. Plans are the user's, so both wait for the
  user.
- Choose between implementation options on your own. Record the choice and the reason in the
  task file or PR body, not as a question. A go-ahead from the user settles only what it names.
  Record a call inferred from it as the root's default, with its reason, never as the user's
  ruling.
- When a problem occurs a second time, or the same call to the user appears in two catch-ups,
  file one `process` issue at once. The issue names the cause and the structural fix, and it has
  an owner. Every catch-up or milestone `Next up` line about that problem links it. A standing
  rule the user gives in chat, or the second identical per-PR ask that names a skill or a check,
  goes into a rules PR in the same session.

## PR owners carry their PR

This section is in `references/pr-owner.md`, except the footer rule below, which every poster follows.

Every agent that posts to GitHub follows the Attribution section of the root CLAUDE.md.
Use the footer for the agent that posted. This covers PR bodies, issues and comments. Each
agent's report lists the ids of its posts. The watcher uses the ids of issue and PR conversation
comments to suppress echoes from the current session (see Watchers).

## Rounds

- **Blocking only.** A round fixes only blocking findings, everywhere, playbooks included. A
  finding blocks when a run at the head or a line of the diff shows it: a cheat the gate accepts,
  a wrong result, a red check, a security check added or restored without the cheat case that
  pins it (`docs/process.md`, Security fixes), or a doc line the PR made wrong. A new or changed decision function with no theorem or property test, and no line saying it is
  glue, also blocks (`docs/process.md`, Libraries). A check, cheat
  case, theorem or `expect` line that the diff removes or weakens also blocks. Examples are a
  deleted case, `reject@N` relaxed to `reject`, or a check that a conflict resolution drops. These
  block because weakening one is a spec change for the user (`references/pr-owner.md`, PR owners carry their PR, step 5). A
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
- Minor findings go into one `follow-up` issue per PR, which the PR body links. The PR owner files
  the minor findings it holds in its round, and the root files those of a verifier's report. A minor
  fix joins a round only when it is one line in a file that round already touches. A finding
  deferred to a later plan row goes into that row's task file or issue when it is deferred. A
  finding with no row stays in the follow-up issue, never deferred to "any time".
- A verifier marks each finding blocking or minor. Only a blocking finding starts a round.
- Size a re-review of a design or an issue to its delta, about one lens per named change.
- **Round budget.** A PR gets two rounds. A round in which its owner only rebases, a stack's
  restack included, does not count when the new head keeps the content id of the head the round
  started from (`lake exe mitos-gate content-id origin/main <head>`, both ids from one build of
  `main`'s tool). For a PR in a stack, the parent PR's branch takes the place of `origin/main`. A
  `/mitos-no-comments` pass that only deletes or rewords comments does not count either. A reshape fix that the pass accepts counts as the PR's next round. Before a third
  round starts, the root narrows or splits the PR. The PR keeps its task's change and the blocking
  fixes, and the rest moves to separate PRs or the follow-up issue. Splitting may also mean
  closing the PR and opening smaller replacements, each with a closed scope. The user prefers that
  to saving a sprawled PR, as with #153. Each replacement links the closed PR and carries over
  that PR's unanswered comments from the user and its open security threads. The closed PR's round
  count carries over to the replacements, and a second replacement of the same work goes to the
  user in a catch-up. The third brief names what is left. A PR that still fails after its third
  round stops there. The root starts no fourth round and posts a catch-up that names what still
  fails.

## Ready to merge

- A PR is ready when CI is green at its head: `gate` and every other required check, with every
  review thread answered. No rule or tool asks for a verdict, a PASS, a reviewer of a given model
  or effort, or a claim of which model wrote the code. The machine checks stay in CI: the kernel,
  no `sorry`, the standard axioms, the comparator, the lint and the sandbox, the imports table,
  the locks, `spec-approved` and the cheat corpus (`docs/process.md`, What runs where). Who
  merges is in What stays with the user.
- The root may spawn a verifier (see Roles) when it judges a second look useful, such as on a
  subtle proof or a security fix. Nothing waits on it. The verifier reads the diff and the CI
  evidence at the head and reports each finding to the root, marked blocking or minor (see
  Rounds). It does not rerun the whole cheat corpus: it reads the `cheat-logs` artifact of the
  latest `ci` run at the head whose cheat shards ran, and runs only the cases the change adds or
  edits (`lake exe mitos-gate cheats <case>...`). A blocking finding goes to a fresh PR owner.
- The owner merges the PRs that What stays with the user keeps for them, on GitHub, by hand or
  with a plain `/land` comment. Never enable auto-merge, and never post a merge command. A PR
  owner that `docs/process.md` lets merge a PR uses a rebase merge pinned to the head that CI
  passed. Otherwise the root stops at merge-ready. Stacked PRs also follow **Stacks**
  (`references/stacks.md`).

## Stacks

This section is in `references/stacks.md`.

## Working rules

- A foreground Bash command times out at 600000 ms, and a background one at 7200000 ms (2 hours)
  at most. Long waits on GitHub go to the root's monitor (see `references/root.md`, Watchers). A wait inside an agent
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
- When you are stuck on a proof, follow the task file's escalation order. If the statement looks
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
- When a cause is in a path the user keeps, the PR owner who patches the symptom also opens the
  structural PR next to that patch. Batch rule and tool changes that wait for the user into one
  open PR per batch.
- **Outside the repo.** GitHub settings, branch protection, environment network access, pinning
  an issue, anything that sends messages or costs money. Automation that multiplies pushes, such
  as a bot that rebases every open PR on each merge, costs money too. Each push starts CI, so a
  proposal for such automation lists what one push triggers.

## Catching the user up

This section is in `references/root.md`.

## Research

This section is in `references/root.md`.
