# Claude Code skills and hooks

Project skills (`skills/`), hooks (`hooks/`) and scripts (`scripts/`) for this repository.

| Name | Kind | How it runs | What it does |
|---|---|---|---|
| `kitimark-mode` | skill | loaded by `CLAUDE.md` | shared workflow in `docs/process.md` and owner decisions |
| `hooks/check-no-session-link.sh` | hook | before every Bash call and GitHub MCP tool, from `settings.json` | blocks a commit or GitHub write that holds a session link or a `Claude-Session:` line, in the command, an MCP input or a body file it names, and any Bash command whose text names a PR create (mentions included) unless it is `scripts/open-pr.sh` run alone; `hooks/check-no-session-link.test.sh` tests it |
| `scripts/open-pr.sh` | script | a PR owner runs it to open a PR (`kitimark-mode`, `references/pr-owner.md`, PR owners carry their PR) | creates the PR, reads the body back, and patches it clean when the session proxy added a session link at create; `scripts/open-pr.test.sh` tests it offline |
| `scripts/usage-sum.sh` | script | by hand, for a run record's token sum (`ops/runs/README.md`) | sums output and cache-read tokens over session journals; `scripts/usage-sum.test.sh` tests it |
| `/pre-pr-review` | skill | optional | checks scope, tests and PR evidence |
| `/principle-split-by-topic` | skill | you type it, or another skill reads it when a file gains a topic | mitos's own principle: one file owns one topic, and each statement sits beside its definition |

## Neutral copy

Claude Code keeps following `.claude/skills`. `.agents/skills` is the harness-neutral copy for a host that does not load this tree. A rewrite-class edit here (`kitimark-mode`, `pre-pr-review`) is unfinished until the neutral body matches and `python3 .agents/scripts/agents-skills.py stamp` then `check` both succeed. `principle-split-by-topic` is a mirror row: edit the file here, and `agents-skills.py sync` copies it to `.agents/skills`; `check` fails while the copy differs or holds a host-specific token such as `subagent_type`. Neither command writes a rewrite body.
