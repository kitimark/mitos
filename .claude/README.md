# Claude Code skills and agents

Project skills (`skills/`), subagents (`agents/`), hooks (`hooks/`) and scripts (`scripts/`) for
this repository. pstack (MIT; see `THIRD_PARTY_NOTICES.md`) is vendored byte for byte under
`skills/pstack/`, and every change mitos makes to it lives in a `mitos-*` skill or agent.

| Name | Kind | How it runs | What it does |
|---|---|---|---|
| `kitimark-mode` | skill | loaded by `CLAUDE.md` | shared workflow in `docs/process.md` and owner decisions |
| `hooks/check-no-session-link.sh` | hook | before every Bash call and GitHub MCP tool, from `settings.json` | blocks a commit or GitHub write that holds a session link or a `Claude-Session:` line, in the command, an MCP input or a body file it names, and any Bash command whose text names a PR create (mentions included) unless it is `scripts/open-pr.sh` run alone; `hooks/check-no-session-link.test.sh` tests it |
| `hooks/pr-state.sh` | hook | on demand | Reports GitHub PRs, exact-head gate status, conflicts, owner comments and rule freshness. It is read-only and never decides whether to merge. |
| `scripts/watch-github.sh` | script | optional for requested watches or multi-PR coordination | polls GitHub REST every 60 s and prints one line per merge, close, new PR, label, assignee, `main` move, owner or agent comment (with its id), and head or finished check of a PR from the owner's account, and nothing otherwise; it leaves out a PR's merge, close, label or assignee line only when the root's own writes recorded with `scripts/watch-own.sh` since the poll before account for the whole change; PRs from other accounts are marked `outside` and cost no calls, other check names are only counted, invisible characters are stripped and a poll prints at most 30 lines; it also prints `ci:` lines for a head with no `ci` run, a long queue or a run on an old head, and a new state directory's first poll prints the owner's unanswered comments; `scripts/watch-github.test.sh` tests it offline, with #84's CI history as a regression case |
| `scripts/watch-own.sh` | script | optional during monitoring, after a successful write | records the write in the watch state directory under its own lock; `scripts/watch-github.sh` drops the recorded comment ids across re-arms and uses the other records once in the next poll; `scripts/watch-github.test.sh` tests both |
| `scripts/open-pr.sh` | script | a PR owner runs it to open a PR (`kitimark-mode`, `references/pr-owner.md`, PR owners carry their PR) | creates the PR, reads the body back, and patches it clean when the session proxy added a session link at create; `scripts/open-pr.test.sh` tests it offline |
| `scripts/pre-pr-check.sh` | script | a builder runs it on its committed head before it opens a PR; it is advisory, gates no merge, and is not a CI step | reads the diff from the merge base with `--base` (default `origin/main`) and the files at `HEAD`, with bash, git and python3 only, and prints one `pre-pr-check: <kind>: <detail>` line per finding (exit 1) or one `clean at <head>` line (exit 0) for a closed list of honest mistakes: `stale-name` (a renamed name that a tracked file still holds), `untested-script` (an added test script that no workflow, `.github/scripts/ci-lane.sh` or `gate-tests.py` glob runs), `mirror` (`agents-skills.py check` fails on a diff that touches the skill trees), `run-log` (a record on the base changed), `touches` (with `--task`, a changed file outside the task's `touches:`), `body` (with `--body-file`, a session or project link, a `Claude-Session:` line or a wrong footer); `scripts/pre-pr-check.test.sh` tests it on scratch repos, with past findings replayed |
| `scripts/sync-pstack.sh` | script | a person or agent runs it with a full upstream commit to move the pin | replaces `skills/pstack/` with `harness/pstack/claude-code` of that `cursor/plugins` commit, rewrites `skills/pstack/PIN.md`, refreshes the copies in `.agents/skills` and `.agents/agents` through `agents-skills.py sync`, and refuses a new upstream skill that a roster row names or a new upstream agent that `.agents/agents` already holds; `scripts/pstack.test.sh` tests it against a scratch upstream |
| `scripts/check-pstack.sh` | script | a CI step on a change to `skills/pstack/` (`--if-changed`), or by hand | fetches the trees of the commit in `PIN.md` from GitHub and fails when a file under `skills/pstack/` differs from upstream by a byte or an executable bit, when one is missing or extra, or when `PIN.md` names another tree or version; `scripts/pstack.test.sh` tests it |
| `/pre-pr-review` | skill | optional | checks scope, tests and PR evidence |
| `/principle-split-by-topic` | skill | you type it, or `/mitos-poteto-mode` and other skills read it when a file gains a topic | mitos's own principle: one file owns one topic, and each statement sits beside its definition |
| `skills/pstack/` | plugin | Claude Code loads the folder as the skills-dir plugin `pstack`, enabled by default, in a trusted interactive session; `-p`, SDK and cloud sessions skip it unless `CLAUDE_CODE_PLUGIN_DIRS` names it, so every wrapper reads pstack files by path | pstack's 60 skills (`/pstack:<name>`) and 2 agents (`pstack:poteto-agent`, `pstack:comment-sicko`), byte for byte at the commit in `PIN.md`; never edit them |
| `/mitos-pstack` | skill | every `mitos-*` skill reads it first; you can type it | where pstack lives, which wrapper replaces which pstack skill, and the changes every pstack skill takes here: model and effort recommendations (no Fable, no `setup-pstack` model rule), mitos agents, worktrees for cloud agents, GitHub through `gh`, MCP or Forge, PRs through `scripts/open-pr.sh`, Claude Code's `/loop` and `skill-creator`, Mermaid for `/visualize`, and merges per `docs/process.md` |
| `/mitos-poteto-mode` | skill | you type it | pstack's poteto-mode with mitos's Subagents section, the slop strip and control skill, the Split by Topic principle, playbook changes (Opening a PR, Babysit, Shipping, Autopilot, Pause safely, Feature, Multi-phase plan, Session pickup), `worker.md` (mitos rules on top of pstack's worker bar), **Forge** in `references/forge.md` (GitHub REST routes, because Claude Code sessions block GraphQL), and `playbooks/orchestrate.md`, which upstream moved to a separate Cursor SDK plugin |
| `mitos-poteto-agent` | agent | spawned inside a `/mitos-poteto-mode` step, with `model` and `effort` from the parent | follows pstack's `poteto-agent` after reading `mitos-poteto-mode` |
| `mitos-comment-sicko` | agent | spawned by `/mitos-no-comments`, on `opus` | follows pstack's `comment-sicko`, but traces how and why with git itself, because a subagent cannot start `/why`'s subagents |
| `/mitos-architect` | skill | you type it, or `/mitos-no-comments` or a playbook follows it | pstack's architect with `opus` and `sonnet` runners through `/mitos-arena`, the module map and invariant rules, the three mitos design red flags, Build depth and Outputs that plan-time designs use (`kitimark-mode`, `references/root.md`) |
| `/mitos-arena`, `/mitos-swarm`, `/mitos-interrogate` | skills | you type them, or a skill or playbook follows them | pstack's arena, swarm and interrogate with runners, judges, workers and adversaries on `opus` and `sonnet` in worktrees |
| `/mitos-how`, `/mitos-why`, `/mitos-teach` | skills | you type them, or another skill follows them | pstack's how, why and teach with mitos's models; `why` reads PR discussions through `gh api` REST routes; `teach` skips the generated image |
| `/mitos-no-comments` | skill | you type it, or request a comment pass | pstack's no-comments with `mitos-comment-sicko` on `opus` on the caller's working tree |
| `/mitos-ketchup` | skill | you type it; here catch-ups go on the issue or PR they are about (`kitimark-mode`) | pstack's ketchup with Mermaid in place of `/visualize` |
| `/mitos-reflect` | skill | you type it | pstack's reflect with the failure-cause step, routing to mitos wrappers, and the `kitimark-mode` rules for applying edits; `scripts/user-turns.sh` lists the user's own turns in a transcript, and `scripts/user-turns.test.sh` tests it |
| `/mitos-show-me-your-work`, `/mitos-figure-it-out`, `/mitos-automate-me` | skills | you type them, or `/mitos-poteto-mode` follows them | pstack's skills with Claude Code transcript paths and mitos's models and skill locations; `/mitos-figure-it-out` adds nothing to `/mitos-pstack` |
| `/mitos-create-verification-skill`, `/mitos-maintain-verification-skill`, `/mitos-create-formal-verification-skill` | skills | you type them | pstack's verification-skill authors, writing to `.agents/skills` with a roster row and policy; the formal one skips the statechart step |

Every other pstack skill, such as `/pstack:unslop`, `/pstack:tdd` and the `principle-*` skills, runs
as it is with the changes in `/mitos-pstack`. The `mitos-*` skills keep `disable-model-invocation:
true`, so they run only when typed. Where one skill uses another, it tells the agent to read the
other's `SKILL.md` by path and follow it, which works regardless of that flag and whether the
plugin loaded.

## Old ports

Before pstack 0.15.51, this folder held hand-edited copies of pstack skills. They are gone. Each
one's mitos change is now in the wrapper of the same name with a `mitos-` prefix, and a copy with
no mitos change (`unslop`, `tdd`, `technical-writing`, `bro`, `in-your-own-words`,
`benchmark-checklist` and the `principle-*` skills) is now the vendored skill.
`principle-type-system-discipline` keeps upstream's pointer to `typescript-best-practices`, which
is now vendored too. Where upstream
itself changed or removed a part since the old pin, upstream's version is followed: architect's
phases and rationale template, how's explorers, why's investigators, reflect's reviewers and the
Multi-phase plan skeleton. Upstream removed `poteto-mode/playbooks/orchestrate.md`,
`scripts/check-plan.mjs` and architect's `references/design-red-flags.md`; the Orchestrate
playbook lives on in `/mitos-poteto-mode`, the Multi-phase plan playbook no longer runs a checker,
and `/mitos-architect` screens a design for its three mitos red flags only, not for the eight
general ones that file listed.

## Neutral copy

Claude Code keeps following `.claude/skills`. `.agents/skills` is the harness-neutral copy for a host that does not load this tree. A rewrite-class edit here (`kitimark-mode`, `mitos-poteto-mode`, `pre-pr-review`) is unfinished until the neutral body matches and `python3 .agents/scripts/agents-skills.py stamp` then `check` both succeed. Every other `mitos-*` skill is a mirror row, and `.claude/agents/mitos-*.md` is mirrored the same way: edit the file here, and `agents-skills.py sync` copies it to `.agents/skills` or `.agents/agents`; `check` fails while the copy differs or holds a host-specific token such as `subagent_type`. `.claude/scripts/sync-pstack.sh` replaces the vendored pstack plugin under `skills/pstack/` and refreshes its copies in `.agents/skills` and `.agents/agents`. `agents-skills.py check` fails when a copy differs from the vendored bytes, and `.claude/scripts/check-pstack.sh` fails when a vendored file differs from upstream. Neither script writes a rewrite body.
