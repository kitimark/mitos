# How the parts are built

**Goal.** The owner accepted the redesign (`design.md`) and is away. They want it built and proved as far as possible, with new coverage cases and the known gaps measured, in one stack of PRs that merges at once. A trial then compares agents with and without `mitos`.

One session builds each part on its own machine. The coordinator joins the parts, opens the PRs and files the issues.

## Read first
`CLAUDE.md` and the skill in it, `docs/process.md`, `cli/README.md`, `cli/readers/README.md`, then `design.md` here and what your part names. `judge.md` attacks the designs. `reports/` is the evidence. Some of it was corrected later, so check a claim before you build on it.

## Rules
- Branch from `origin/claude/epic-planck-qrgt2n-coverage` (main and the new coverage cases). Push only to the branch that your part names. Push each finished unit soon.
- **Open no PR, no issue, no comment.** Send findings to the coordinator with `send_message`. They file them.
- **One commit for one PR.** Each builds and passes alone. Keep a commit reviewable: one concern, best under 600 changed lines. The commit message is the PR text: first line `type(cli): subject`, then `## Why`, `## What changed`, `## Verification` (command, observed result, a failure case), `## Not tried`. Under 40 lines, plain words.
- Attribution as in the owner's CLAUDE.md: no session line, no session link and no model name in a commit or a file. `Co-Authored-By: Claude <noreply@anthropic.com>` is right. The repository is public, so no personal data.
- Leave `eval/coverage/today.tsv` out of your commits. Say in the message which cases change, and how. The coordinator writes the file when joining. A result that gets worse needs a reason that you can show.
- Lean first: a new decision is a pure function with a theorem or a property test. No `sorry`, only the standard axioms. State what a theorem does not say. Never weaken a theorem, a test or a case to get green. If a test pins behaviour that the design changes on purpose, change it and say so in the commit.
- Paths that the owner keeps stay out: `gate/`, `gate-test/`, `eval/cheats/`, `.github/`, `docs/process.md`, `CLAUDE.md`, `AGENTS.md`, `.claude/`, `.cursor/`, `plan/`, `core/Mitos/Core/`, root Lake files. (`cli/Mitos/` is not one of them.)
- `mitos` never judges itself. Truth comes from the compiler, a run, or the code, and is written down before you look at the answer.
- Add a small coverage case for each form that you repair, and for each new gap that you find and do not repair (`eval/coverage/README.md`).
- Repair a problem outside of your part only if it is small, you can prove it, and it blocks you. Else report it with the smallest reproduction.
- Measure before and after. A number has its count of runs. Say what is measured, inferred or a guess.
- Nobody can answer a question. Take the choice that is easier to undo, and say what you chose.

## Tools
Lean 4.37.1 (`cli/lean-toolchain`, from GitHub releases), Go 1.27.5 (`eval/diff/.go-version`), Node 22. `lake --dir cli build mitos mitos-coverage mitos-cli-test`, then `cli/.lake/build/bin/mitos-cli-test <Suite>...` and `lake --dir cli exe mitos-coverage run <words>`. Keep a foreground command near one minute and run the rest in the background.

## Report
When a unit is pushed, and at the end: what works now, the commits, results of the cases before and after, the theorems with what they say, what is not done, and findings. Answer first, short sentences, under 60 lines. After your last report, wait. The coordinator may ask you to rebase or repair.

## Parts and the files that they own
| Part | Branch ending | Owns |
|---|---|---|
| answer | `-answer` | `cli/Cli/Direct*.lean`, `Reply.lean`, `Show.lean`, `Ask.lean`, `Commands/Ask.lean`, `Apart.lean`, new `RuleBook.lean`, new `cli/Mitos/Missing.lean`, `cli/skills/` |
| go | `-go` | `cli/readers/go/`, but `main.go` and `out.go` only for new lines |
| go tests | `-gotests` | how `cli/readers/go` loads and marks tests, `Wired.unread` |
| lean | `-lean` | `cli/readers/lean/`, `cli/wiring/lean.toml` |
| ts | `-ts` | `cli/readers/ts/` |
| key | `-key` | `cli/Cli/Reader.lean`, `Kept.lean`, new `Store.lean`, what each reader prints of the files that it asked for |
| program | `-program` | the skip of one program, `cli/Cli/Walked.lean` |
| checks | `-checks` | `cli/Cli/Run/`, `Ci*.lean`, `Checks`, `Repo.lean`, `Shell.lean`, `Scripts.lean` |
| judges | `-judges` | `cli/Coverage/`, `eval/coverage/` but the cases of others |

All branches start with `claude/epic-planck-qrgt2n`. A change in a file of another part has to be small. Name it in the report.
