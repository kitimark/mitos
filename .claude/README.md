# Claude Code skills and hooks

Project skills (`skills/`), hooks (`hooks/`) and scripts (`scripts/`) for this repository. pstack
(MIT; see `THIRD_PARTY_NOTICES.md`) is vendored byte for byte under `skills/pstack/`, and its skills
run as upstream ships them.

| Name | Kind | How it runs | What it does |
|---|---|---|---|
| `kitimark-mode` | skill | loaded by `CLAUDE.md` | shared workflow in `docs/process.md` and owner decisions |
| `hooks/check-no-session-link.sh` | hook | before every Bash call and GitHub MCP tool, from `settings.json` | blocks a commit or GitHub write that holds a session link (`claude.ai/code/session_`), a project link (`claude.ai/code/project/`) or a `Claude-Session:` line, in the command, an MCP input or a body file it names, and any Bash command whose text names a PR create (mentions included) unless it is `scripts/open-pr.sh` run alone; `hooks/check-no-session-link.test.sh` tests it |
| `hooks/check-no-merge-command.sh` | hook | before every Bash call and GitHub MCP tool, from `settings.json` | blocks a merge command: a `gh pr comment`, `gh issue comment`, `gh api` call or GitHub MCP write whose comment body, in an argument or a body file it names, is `/land` alone once spaces, tabs, CR and LF are stripped (the local `gh` is the owner's account, so `land-command.yml` would merge), and enabling auto-merge with `gh pr merge --auto` or any command or MCP input that names `enablePullRequestAutoMerge`; `/land` inside prose passes; `hooks/check-no-merge-command.test.sh` tests it |
| `scripts/open-pr.sh` | script | a PR owner runs it to open a PR (`kitimark-mode`, `references/pr-owner.md`, PR owners carry their PR) | creates the PR, reads the body back, and patches it clean when the session proxy added a session link at create; `scripts/open-pr.test.sh` tests it offline |
| `scripts/restack.sh` | script | a PR owner runs it to rebase and push a stack (`kitimark-mode`, `references/stacks.md`) | replays each branch's own commits and pushes the stack in one atomic, leased push; `scripts/restack.test.sh` tests it on a scratch remote |
| `scripts/sync-pstack.sh` | script | a person or agent runs it with a full upstream commit to move the pin | replaces `skills/pstack/` with `harness/pstack/claude-code` of that `cursor/plugins` commit, rewrites `skills/pstack/PIN.md`, refreshes the copies in `.agents/skills` and `.agents/agents` through `agents-skills.py sync`, and refuses a new upstream skill that a roster row names or a new upstream agent that `.agents/agents` already holds; `scripts/pstack.test.sh` tests it against a scratch upstream |
| `scripts/check-pstack.sh` | script | a CI step on a change to `skills/pstack/` (`--if-changed`), or by hand | fetches the trees of the commit in `PIN.md` from GitHub and fails when a file under `skills/pstack/` differs from upstream by a byte or an executable bit, when one is missing or extra, or when `PIN.md` names another tree or version; `scripts/pstack.test.sh` tests it |
| `/pre-pr-review` | skill | optional | checks scope, tests and PR evidence |
| `/principle-split-by-topic` | skill | you type it, or another skill reads it when a file gains a topic | mitos's own principle: one file owns one topic, and each statement sits beside its definition |
| `skills/pstack/` | plugin | Claude Code loads the folder as the skills-dir plugin `pstack`, enabled by default, in a trusted interactive session; `-p`, SDK and cloud sessions skip it unless `CLAUDE_CODE_PLUGIN_DIRS` names it | pstack's 60 skills (`/pstack:<name>`) and 2 agents (`pstack:poteto-agent`, `pstack:comment-sicko`), byte for byte at the commit in `PIN.md`; never edit them |

Every pstack skill, such as `/pstack:unslop`, `/pstack:tdd` and the `principle-*` skills, runs as it
is. Where a pstack skill differs from `docs/process.md`, for example on merges, `docs/process.md` wins.

## Neutral copy

Claude Code keeps following `.claude/skills`. `.agents/skills` is the harness-neutral copy for a host that does not load this tree. `kitimark-mode` and `pre-pr-review` are rewrite rows: `python3 .agents/scripts/agents-skills.py stamp` refuses when only one copy changed (`--one-side <name>` for a one-host edit), and `check` fails until both copies match their stamps. `principle-split-by-topic` is a mirror row: edit the file here, and `agents-skills.py sync` copies it to `.agents/skills`; `check` fails while the copy differs or holds a host-specific token such as `subagent_type`. `.claude/scripts/sync-pstack.sh` replaces the vendored pstack plugin under `skills/pstack/` and refreshes its copies in `.agents/skills` and `.agents/agents`. `agents-skills.py check` fails when a copy differs from the vendored bytes, and `.claude/scripts/check-pstack.sh` fails when a vendored file differs from upstream. Neither script writes a rewrite body.
