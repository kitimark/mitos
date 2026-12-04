# Claude Code skills and agents

Project skills (`skills/`), subagents (`agents/`), hooks (`hooks/`) and scripts (`scripts/`) for
this repository. Most are adapted from pstack (MIT); see `THIRD_PARTY_NOTICES.md`.

| Name | Kind | How it runs | What it does |
|---|---|---|---|
| `kitimark-mode` | skill | always: `CLAUDE.md` imports its `SKILL.md` (added in PR #2), and each role reads the files under `references/` that its table names | the session delegates to agents with a model and effort per role; how much agents decide alone in this repo |
| `hooks/check-agent-spawn.sh` | hook | before every Agent call, and after it (`PostToolUse`, `PostToolUseFailure`, which record each foreground `probe` call), from `settings.json` | warns when a spawn leaves out `model` or `effort`, a fork sets either, `run_in_background` is not true (a call whose whole prompt is `probe` is exempt), or a PR owner or verifier has no worktree; warns when a brief claims a model (`opus`, `sonnet`, `haiku` or `fable`) is at its limit or downgrades away from it and no completed `probe` of it is on record from the last hour; warns when a spawn's `model` names `fable` and its brief does not say that the owner asked for Fable on this task (a `probe` call is exempt); passes on `pr-state.sh`'s rules-freshness note; it never blocks; `hooks/check-agent-spawn.test.sh` tests it |
| `hooks/check-no-session-link.sh` | hook | before every Bash call and GitHub MCP tool, from `settings.json` | blocks a commit or GitHub write that holds a session link or a `Claude-Session:` line, in the command, an MCP input or a body file it names, and any Bash command whose text names a PR create (mentions included) unless it is `scripts/open-pr.sh` run alone; `hooks/check-no-session-link.test.sh` tests it |
| `hooks/pr-state.sh` | hook | at session start and before every prompt, from `settings.json` | prints live GitHub PR state (open PRs, closes in the last 24h, main and its latest `ci` run) from read-only `gh api` calls, so the root reads state instead of recalling it; for up to ten listed PRs it checks owner and same-repository PRs regardless of opener. It shows a PR-local hold reason or queue eligibility for ordinary rows. The full Land snapshot selects the queue front. Ordinary candidates have a read-only plan. If only the mutable spec label selected protected policy, the hook withholds its direct merge command. For protected rows it adds `gate` at the head, the protected provenance result, unanswered owner comments and whether the PR touches a user-kept path, and a merge command pinned to the head only when native provenance admission passes and the PR can merge (anything else shows as `conflict=` instead: `needs-rebase`, `dirty`, `behind` main, `blocked`, `not-rebaseable`, `head-moved` when the PR's head differs from the listed one, `not-computed` when GitHub has not computed it or reports a state the hook does not know, and `unreadable`; only `clean`, `unstable` and `has_hooks` can merge); it names the rule files that changed on `main` since the session loaded its rules, and each open PR whose body holds a session link; every GitHub string is sanitized, and any failure or odd answer prints one `GitHub state unavailable` line; `hooks/pr-state.test.sh` tests it |
| `scripts/watch-github.sh` | script | the root's Monitor runs it, re-armed every 30 minutes (`kitimark-mode`, `references/root.md`, Watchers) | polls GitHub REST every 60 s and prints one line per merge, close, new PR, label, assignee, `main` move, comment from the owner (with its id), and head or finished check of a PR from the owner's account, and nothing otherwise; it leaves out a PR's merge, close, label or assignee line only when the root's own writes recorded with `scripts/watch-own.sh` since the poll before account for the whole change; PRs from other accounts are marked `outside` and cost no calls, other check names are only counted, invisible characters are stripped and a poll prints at most 30 lines; it also prints `ci:` lines for a head with no `ci` run, a long queue or a run on an old head, and a new state directory's first poll prints the owner's comments that no footer comment follows; `scripts/watch-github.test.sh` tests it offline, with #84's CI history as a regression case |
| `scripts/watch-own.sh` | script | the root runs it right after each assignment, label change, merge or close it makes on a PR succeeds (`kitimark-mode`, `references/root.md`, Watchers) | appends one record of that write to the watch state directory under its own lock; the next poll of `scripts/watch-github.sh` uses the records to leave out the write's echo and then drops them; `scripts/watch-github.test.sh` tests both |
| `scripts/open-pr.sh` | script | a PR owner runs it to open a PR (`kitimark-mode`, `references/pr-owner.md`, PR owners carry their PR) | creates the PR, reads the body back, and patches it clean when the session proxy added a session link at create; `scripts/open-pr.test.sh` tests it offline |
| `scripts/pre-pr-check.sh` | script | a builder runs it on its committed head before it opens a PR; it is advisory, gates no merge, and is not a CI step | reads the diff from the merge base with `--base` (default `origin/main`) and the files at `HEAD`, with bash, git and python3 only, and prints one `pre-pr-check: <kind>: <detail>` line per finding (exit 1) or one `clean at <head>` line (exit 0) for a closed list of honest mistakes: `stale-name` (a renamed name that a tracked file still holds), `untested-script` (an added test script that no workflow or `docs/process.md` names), `mirror` (`agents-skills.py check` fails on a diff that touches the skill trees), `run-log` (a record on the base changed), `touches` (with `--task`, a changed file outside the task's `touches:`), `body` (with `--body-file`, a session or project link, a `Claude-Session:` line or a wrong footer) and `review` (with `--body-file`, no `## Local review` section, no `head:` line in it, a `head:` line that names no SHA, no commit or no ancestor of `HEAD`, or a drift, pin, scope or Comment Sicko line that is missing or holds a placeholder such as `<model>` or `not run yet`); `scripts/pre-pr-check.test.sh` tests it on scratch repos, with past findings replayed |
| `/automate-me` | skill | you type it | mines past sessions and drafts or updates a `<handle>-mode` skill |
| `/no-comments` | skill | you type it, poteto-mode runs it before review, or `/pre-pr-review` runs it before a PR opens | spawns `comment-sicko` on a scope, reviews its report, fixes accepted flags |
| `comment-sicko` | agent | spawned by `/no-comments` | deletes comments outside a short keep-list; flags code to reshape |
| `/pre-pr-review` | skill | a PR owner follows it before its PR opens (`kitimark-mode`, `references/pr-owner.md`, PR owners carry their PR, step 3), and its Later rounds section at each later round head (after a rebase with no conflict and no body edit other than the `head:` line, only the body check); a PR owner cannot spawn, so it returns `pre-PR head ready <sha>` (or `drift head ready <sha>` at a later round) and the root spawns the reviewers | runs `scripts/pre-pr-check.sh`, then `drift-reviewer`, `pin-reviewer`, `scope-reviewer` and `/no-comments` on the committed head and the draft body; the owner fixes what its diff created, files the rest in the PR's follow-up issue, and fills in the body's `## Local review` section, the same on every host; at each later round head, it runs the drift lens again on the delta and the body before the owner reports, except after a rebase with no conflict and no body edit other than the `head:` line, which needs only the body check; the section is self-reported, and the reviews are inputs, not verdicts |
| `drift-reviewer` | agent | spawned for `/pre-pr-review`, on `sonnet` at `high`, before the PR opens and again on each later round's delta, except after a rebase with no conflict | reports each doc, task file, plan row, README, skill or body line that the diff made wrong, found by the diff's names and by its behaviours' concept words, each clause that a rewritten line lost, and each rule that a sibling rule file (`docs/process.md`, `CLAUDE.md`, `AGENTS.md`, a skill, playbook or agent file, in either tree) now states differently; edits nothing |
| `pin-reviewer` | agent | spawned for `/pre-pr-review`, on `opus` at `high`, in a worktree | writes the one-line mutant of each guard the diff adds, runs its test in a scratch copy, and reports each mutant that stays green with the case that would pin it; no Lean build without a build budget |
| `scope-reviewer` | agent | spawned for `/pre-pr-review`, on `sonnet` at `medium` | checks the draft body and the task file: the closed scope list of each added check, `Closes` or `Part of`, the Done-when boxes and `library:`, and the open `follow-up` issues to link; reads GitHub only |
| `/how` | skill | you type it, or `/no-comments` or poteto-mode follows it | explains how a part of the code works, with parallel explorers |
| `/why` | skill | you type it, or `/no-comments` or poteto-mode follows it | cited history of why code is shaped as it is |
| `/unslop` | skill | you type it, or `/automate-me` or poteto-mode follows it | cuts AI-sounding patterns from prose |
| `/poteto-mode` | skill | you type it | poteto's working style, with principles, 22 task playbooks, subagent and model rules, reply style |
| `poteto-agent` | agent | spawned inside a poteto-mode playbook step | reads poteto-mode first, then does one delegated code or helper task |
| `principle-*` (25) | skills | poteto-mode and other skills read the one that applies; you can type one | one engineering principle each, such as `principle-prove-it-works` |
| `/architect` | skill | you type it, or `/no-comments` or a poteto-mode playbook follows it | sketches types and signatures with two or more parallel designs before code |
| `/arena` | skill | you type it, or `/architect`, `/interrogate` or a playbook follows it | N candidates on one task, a cross-judge, a base, grafts from the rest |
| `/swarm` | skill | you type it, or a playbook follows it | fans out N workers and returns one report |
| `/interrogate` | skill | you type it, or a playbook follows it | adversaries try to break a change; only findings a run proves survive |
| `/in-your-own-words` | skill | you type it, or `/interrogate` follows it | restates the user's goal |
| `/benchmark-checklist` | skill | you type it, or a playbook follows it | vets a perf number before you report or act on it |
| `/figure-it-out` | skill | you type it, or poteto-mode routes to it | designs a bespoke playbook for large or unattended work |
| `/ketchup` | skill | you type it; the Autopilot playbooks name it, but here their catch-ups go on the issue or PR they are about (`kitimark-mode`) | catches the user up in chat and lists the calls waiting on them |
| `/bro` | skill | you type it; `/ketchup` borrows its voice | restates the last message in plain words |
| `/tdd` | skill | you type it, or the Bug fix playbook follows it | failing regression test first, then the fix |
| `/show-me-your-work` | skill | you type it, or poteto-mode follows it on long or unattended work | a TSV decision trail plus a cross-model review of it |
| `/reflect` | skill | you type it | three reviewers mine the session and route learnings to skill edits; `scripts/user-turns.sh` lists the user's own turns in a transcript, and `scripts/user-turns.test.sh` tests it |
| `/technical-writing` | skill | you type it, or poteto-mode follows it for docs, PRs and commits | layered writing standard for docs, PR bodies and commit messages |
| `scripts/bot-review.sh` | script | the root runs it before a catch-up hands the owner a PR (`kitimark-mode`, `references/root.md`, Catching the user up) | prints whether CodeRabbit reviewed the PR's head (`reviewed`, `paused`, `behind`, `refused` or `pending`) from read-only `gh api` calls, and reads `reviewed … (carried from <sha>)`, with no request, when its newest review is of an earlier commit that `scripts/carry.sh --no-build` says covers the head (a rebase only), or adds `; carry not checked: <why>` when that check cannot run; with `--request` it asks CodeRabbit to review a paused or missed head; `scripts/watch-github.sh` prints `pr #N coderabbit skipped at <head> while assigned` when a PR assigned to the owner reaches them without that review; `scripts/bot-review.test.sh` tests it offline |
| `scripts/carry.sh` | script | `scripts/bot-review.sh` runs it with `--no-build`; the root or a PR owner runs it to decide whether a verdict or a review at an earlier head covers the head of a PR (`kitimark-mode`, `references/verdicts.md`, Verdicts) | prints `carry #<pr>: <commit> covers <head>` (exit 0) or `does not cover` (exit 1) from `mitos-gate carry origin/main` of main's tool, over the pushes of the PR's branch from read-only `gh api` calls; an error is one `carry:` line and exit 2; `scripts/lib/main-tool.sh` keeps main's tool, a `mitos-gate` built in a checkout of `origin/main` inside the clone's git directory, and builds it for `carry.sh` without `--no-build`; `scripts/carry.test.sh` and `scripts/main-tool.test.sh` test them offline, with a stub `lake` |
| `scripts/land.sh queue` | script | an owner inspects open requests, optionally with `--limit N` | reads visible PR comments, reviews, route and CI from GitHub, then prints an advisory queue for manual merges. [Usage and limits](../README.md#inspect-the-open-land-queue) |
| `scripts/land.sh <pr>` | script | an agent runs `scripts/land.sh <pr>` and repeats it until it answers `merged` or `stopped` (plan row P1-013; no rule sends a merge through it until P1-015) | one step of `land` for one PR, as `claude/orchestrator`: it takes one landing snapshot with main's tool (`scripts/lib/land-snapshot.sh`: main's `gate/snapshot-fetch.sh`, main's `mitos-gate snapshot` and the dashboard number of main's `land.yml`), asks `mitos-gate land`, and does only what its `step` says; it prints one line, `land #<pr>: merged <head>` (exit 0), `stopped: <why>` (exit 1), or `entered <head>, record <id>` or `waiting: <for what>` (exit 3), and an error is one `land:` line and exit 2; its only writes, at most one a call, are the land record comment and the rebase merge pinned to the head, each after it reads the PR, its conversation and the dashboard again, and, only on a protected `awaitGate` step whose head is the snapshot head and whose gate is `cancelled`, a re-run of the failed jobs of the run that fetch saved for it; the caller waits on ordinary CI without writing. The protected snapshot reads a `gate` that failed or was cancelled from that run (`pending` only when that run is this check at this head and is not over, because a re-run creates its `gate` only once `prove` ends; `cancelled` only when that run's conclusion is `cancelled`, the attempt is below 3, the check is one of its jobs, a note starts with `The run was canceled by @`, and no note starts with the timeout sentence; a timeout annotation on a job that did not conclude `cancelled` leaves the run cancelled; red otherwise, including a run that is not this check at this head, a failed run, a timed-out cancelled job, the third attempt, and a run, jobs or annotations that cannot be read, which stop as `stuck red`); `present` is always nothing to do, so it never merges a PR on a path the owner keeps; `scripts/land.test.sh` tests it offline against the real `mitos-gate land` and `speech`, and `scripts/land.test.sh --mutants` checks that each of its edited copies fails a case |

All the ported skills keep pstack's `disable-model-invocation: true`, so they run only when typed.
Where one skill uses another, it tells the agent to read the other's `SKILL.md` and follow it,
which works regardless of that flag.

## Changes from pstack

- Cursor's `Task` tool → the Agent tool; `readonly: true` → `subagent_type: "Explore"`;
  `generalPurpose` → `general-purpose`; `AskQuestion` → `AskUserQuestion` (2–4 options per
  question).
- Model slugs and the `pstack-models.mdc` rule → fixed aliases. In the PR #3 skills, explorers and
  investigators run on `sonnet`, and the explainer, synthesizer and `comment-sicko` on `opus`. In
  poteto-mode and its closure, code delegates and swarm workers run on `sonnet`, and judgment,
  prose and the hardest changes run on `opus`. For a PR verdict, choose the verifier under
  `.claude/skills/kitimark-mode/references/verdicts.md`. The reasoning level goes through the
  Agent tool's `effort`, starting at `xhigh`. The `kitimark-mode` role table sets both for each
  role. Cursor's fast mode has no counterpart and is dropped.
- pstack pairs a Claude model with a Grok model for a second opinion (arena runners and
  cross-judge, architect runners, interrogate adversaries, reflect reviewers, the
  show-me-your-work reviewer, an Orchestrate verifier). Claude Code offers only Claude models, so
  the port pairs `opus` with `sonnet`. Agreement between them is weaker evidence than agreement
  across families.
- `.cursor/` paths and Cursor transcripts → `.claude/` paths and `~/.claude/projects/<slug>/`; in
  cloud sessions, past sessions are read with `list_sessions` / `list_events`.
- `create-skill` (Cursor built-in) → the `skill-creator` skill, or direct authoring.
- Cursor cloud agents (`environment: "cloud"`, `cloud_base_branch`) → background subagents with
  `isolation: "worktree"`, told which branch to check out. The Cursor agent store and Project
  tracker → a directory outside every worktree that the root names in each brief.
- Origin, Graphite and Cursor's built-in PR tool → `gh` or the GitHub MCP tools.
- `/loop` (Cursor built-in) → the `/loop` skill that ships with Claude Code.
- `comment-sicko` investigates suspicious claims itself with git instead of calling `/how` and
  `/why`; `/no-comments` step 2 runs the full skills on what remains in doubt.
- `/no-comments` is re-synced with upstream commit `63912a9`. It names `how`, `why`, `architect`,
  `principle-fix-root-causes` and `principle-redesign-from-first-principles` as upstream does, and
  one line before its steps says to read a named skill's `SKILL.md` and follow it. Its other
  changes are the Agent tool, `model` and `effort` in place of reasoning level and speed, and
  `AskUserQuestion`. `comment-sicko` edits the caller's working tree, as upstream's does. An
  isolated worktree starts from the default branch, so it would miss the caller's branch and
  uncommitted changes. `setup-pstack` is not ported at all.

### poteto-mode closure

Each node that poteto-mode, its playbooks, or the skills they route to name, and what the port
does with it.

| Node | Decision | Replacement or note |
|---|---|---|
| `poteto-mode/SKILL.md` | ported, trimmed | Subagents section rewritten for fixed models; `deslop` and the control skills replaced inline (below) |
| playbooks (22) | ported | Babysit, Shipping, Opening a PR, Autopilot-full, Orchestrate and Multi-phase plan trimmed of Origin, cloud agents and the built-in PR tool |
| `playbooks/worktree-cleanup.md` | dropped | its lever reads Cursor transcripts and Origin, and half of it is macOS simulator cleanup; Claude Code removes an unchanged subagent worktree on its own |
| `references/bugbot-triage.md` | ported | unchanged |
| `scripts/check-plan.mjs` | ported | unchanged; Node only, reads one file, writes nothing; the Multi-phase plan playbook runs it |
| `scripts/check-plan.test.ts`, `package.json`, `bun.lock` | dropped | Bun test harness for the script above |
| `scripts/watch-pr/` (TypeScript), `scripts/bootstrap.ts` | dropped | about 2,500 lines of TypeScript that run `bun install` at first use; Babysit and Shipping now read the same facts through `gh api` REST routes or the GitHub MCP tools (**Forge** in `playbooks/opening-a-pr.md`, because Claude Code sessions block GraphQL), with GitHub's merge-queue verdicts left out |
| `scripts/worktree-audit.sh` | dropped | with its playbook |
| `principle-*` (24) | ported | unchanged, except `principle-type-system-discipline` loses its pointer to `typescript-best-practices` |
| `typescript-best-practices` | dropped | only that pointer named it; this repo is Lean |
| `architect` (+3 references) | ported | runners `opus` and `sonnet` |
| `arena` | ported | runners `opus` and `sonnet`; the judge runs on whichever the parent does not |
| `swarm` | ported | workers `general-purpose` on `sonnet` in a worktree; a verifying worker runs on the model its author did not use |
| `interrogate` | ported | adversaries `general-purpose` in a worktree |
| `in-your-own-words`, `benchmark-checklist`, `tdd`, `technical-writing`, `bro` | ported | unchanged |
| `figure-it-out` | ported | drops the fast-mode clause, like every file that picks a reasoning level |
| `ketchup` | ported | `/visualize` (Cursor) → Mermaid diagrams and charts |
| `show-me-your-work` (+ template, `scripts/log.sh`) | ported | transcript path; `log.sh` only appends one row to a TSV file |
| `reflect` (+4 references) | ported | transcript path, `general-purpose`, models, `skill-creator` |
| `how`, `why` | already ported in PR #3 | `how` explorers run on `sonnet`; both pick each spawn's `effort` per poteto-mode's Subagents section |
| `no-comments` | ported in PR #3, re-synced with upstream `63912a9` | see the change list above |
| `unslop` | already ported in PR #3 | unchanged |
| `poteto-agent` (agent) | ported | finds poteto-mode under `.claude/skills/` or `~/.claude/skills/`; `is_background` dropped, callers pass `run_in_background` |
| `create-skill` (Cursor built-in) | replaced | `skill-creator` |
| `deslop` (`cursor-team-kit`) | replaced | "the slop strip", one inline step in poteto-mode's Non-negotiables |
| `control-ui`, `control-cli` (`cursor-team-kit`) | replaced | an inline definition of a control skill, with Bash or `tmux` for a CLI or TUI and a browser MCP, Playwright or `/run` for a UI |
| Cursor's built-in babysit skill | dropped | only named to say "do not route there" |
| `setup-pstack`, `pstack-models.mdc` | dropped | fixed model defaults in each file |
| Cursor cloud agents, Origin, Graphite, agent store | dropped | see the change list above |

## Neutral copy

Claude Code keeps following `.claude/skills`. `.agents/skills` is the harness-neutral copy for a host that does not load this tree. A rewrite-class edit here is unfinished until the neutral body matches and `python3 .agents/scripts/agents-skills.py stamp` then `check` both succeed. `.agents/scripts/resync-pstack.sh` refreshes vendored skills into `.agents/skills` and agents into `.agents/agents`, then syncs the mirror rows. It does not overwrite a rewrite body.
