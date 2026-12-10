Read pstack's poteto-mode `worker.md` and follow it: `.claude/skills/pstack/skills/poteto-mode/worker.md` in Claude Code, `.agents/skills/poteto-mode/worker.md` elsewhere. In this repository these changes apply to it:

- If you start an agent, the first line of its kickoff names this file, with its absolute path, not pstack's.
- The **kitimark-mode** skill and `docs/process.md` are part of the bar in every kickoff. The checks they and your role's `references/` files require, such as **pre-pr-review** before a PR opens, are not gates above the bar.
- Hold or block by the **kitimark-mode** Rounds rules.
- A PR body also carries what `docs/process.md`, **pre-pr-review** and your brief ask for, such as `## Local review` and the lines your brief puts first. Those do not count toward the 40 lines.
- docs/process.md wins where a playbook says to merge. Never enable auto-merge, and never post a merge command.
