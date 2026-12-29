# Handover: refactor `cli/` and fix its bugs, in three stacks

The owner asked for all of it: fix the bugs, split the files so that each has one responsibility, and prove more. Three sessions work at
the same time, and each owns files. This branch is for the handover only. **Never merge it, and never copy `handoff/` into a PR.**
Investigated at a93d300d, which equals `main` 5ef25154. Check what has changed since.

| Session | Owns |
|---|---|
| `readers` | `cli/readers/`, `cli/Cli/Reader.lean`, `cli/Cli/Extension.lean`, `cli/wiring/`, suites Values GoBroken Callers Library Grpc Connect Contract Lean LeanActs LeanUnfolds TypeScript Reader Cheats Acme |
| `ask` | `cli/Mitos/`, `cli/Main.lean`, `cli/proofs/`, `cli/Cli/{Wired,Direct,Code,Ask,Lead,Rules,Found,Config}.lean`, suites Direct Written Names Holes Config First |
| `checks` | `cli/lakefile.toml`, `cli/Cli/{Passed,Run,Before,Repo,Show,Scripts,Shell,Ci,Lake,Imports,Facts,Table,Uses,Setup}.lean`, suites Checks Run Scripts Skills Uses Imports Projects Kit |

- Edit only files that you own. Shared: a row in `cli/CliTest/Main.lean`, `cli/README.md` (only lines about your change), new files in your area.
  If you need a change in a file of another session, do not make it. Say so in your report, or work around it.
- An `import` line that has to change in a file you do not own because you moved a module: keep the old module as a file that only does
  `public import` of the new ones, so nobody else has to change. Say so in the PR.

## How to work
1. `git fetch origin main claude/quirky-turing-z4kr6v`, and read this folder with `git worktree add <scratch>/handoff origin/claude/quirky-turing-z4kr6v`.
   `. <scratch>/handoff/handoff/setup.sh <scratch>/tools` from the root of your checkout installs Lean and builds (about a minute).
2. Read `CLAUDE.md`, `.claude/skills/kitimark-mode/SKILL.md` with `references/pr-owner.md` and `references/stacks.md`, `docs/process.md` (How to work).
   They win over this file.
3. One GitHub stack for your session: the bottom PR on `main`, each next one on the branch below. Branch names `claude/cli-<session>-<n>-<topic>`.
   The owner allows pushing to these. Open each as a draft with `.claude/scripts/open-pr.sh`, small, one concern. Moves and behaviour changes are never in one PR.
   Open the first PRs early. Do not collect everything for the end.
4. Mark the stack ready when every PR of it is green. **Do not merge and do not post `/land`:** the owner reviews and lands.
5. No `Claude-Session:` line, session link or model name in a commit, PR or comment. The repository is public.

## Evidence
- **A move changes nothing.** Lean: `round2/dl/tests-same.lean` (hash of the type and value of each declaration, before and after). Readers: byte-identical
  output on `cli/examples/shop` and on this repository. `round1/tests-diff.py` compares the old and the new program on all questions of the suites.
- **A bug fix** has a case in a suite that fails before it. The repro scripts are here. Paths in them point to a scratch folder that is gone, so pass your own.
- **A proof** is about the function that the program runs, not about a copy. No `sorry`, no new axiom, no theorem that repeats a definition.
- The full suites pass at the end of your stack: `lake --dir cli test`.
- Everything that a report here claims is a lead, not a fact. Run it before you rely on it. If a fix turns out large, or changes what an answer means,
  open an issue in place of it and go on. Do not widen the scope: a new bug that you meet outside of your list gets an issue.
- Use `mitos` itself for "who uses this" (`mitos uses <name> --in cli`) and `mitos checks`, and `grep` for text and for each line to edit. Note where it was wrong.

## Report
At the end reply with: the PRs in order with one line each, what is proved now, what you left out and why, issues you opened, and what the owner has to decide.
