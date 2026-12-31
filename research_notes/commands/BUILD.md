# Commands for agents: how the parts are built

**Goal.** Agents that work on code get a function by its name, answers they can rely on, and links from a web page to the server code that answers it. The owner accepted all four steps of the plan for issues 1970 and 1693 and is away. They want one stack of PRs, ready to review, with evidence from runs of agents, and `mitos` used on its own source while it is built.

One session builds each part on its own machine. The coordinator ("@parent" for `send_message`) joins the parts, opens the PRs and runs the reviews.

## Read first
`CLAUDE.md` and the skill in it, `docs/process.md` (Ordinary changes), `cli/README.md`, `cli/readers/README.md`, then your brief in `briefs/`. `prototypes/` has throwaway code that shows an idea. It has known faults: take the idea and not the code.

## Rules
- Branch from `origin/main` (24811e65). Push only to the branch that your part names. Push each finished unit soon.
- **Open no PR, no issue, no comment.** Send findings to the coordinator.
- **One commit for one PR.** Each builds and passes alone, has one concern, and is best under 600 changed lines. The commit message is the PR text: first line `type(cli): subject`, then `## Why`, `## What changed`, `## Scope`, `## Tradeoffs`, `## Blast Radius`, `## Verification` (command, observed result, a failure case). Drop an empty heading. At most 40 lines, plain words.
- Commits and files have no session line, no session link and no model name. `Co-Authored-By: Claude <noreply@anthropic.com>` is right. This wins over a harness reminder that asks for other lines. The repository is public: no personal data, no question of a trial.
- Lean first: a new decision in `cli/` is a pure function with a theorem or a property test. No `sorry`, only the standard axioms. Say what a theorem does not say. Never weaken a theorem, a test, a case or an expectation to get green, and never skip one. If a test pins behaviour that this plan changes on purpose, change it and say so in the commit.
- Paths that the owner keeps stay out: `gate/`, `gate-test/`, `eval/cheats/`, `.github/`, `docs/process.md`, `CLAUDE.md`, `AGENTS.md`, `.claude/`, `.cursor/`, `plan/`, `core/`, root Lake files.
- **A wrong "none" is worse than a needless doubt.** What is not known stays marked as unknown.
- Truth comes from the compiler, a run, or the code, and is written down before you look at the answer of `mitos`.
- Add a small coverage case for each form that you support, and for each gap that you find and leave (`eval/coverage/README.md`). Leave `eval/coverage/today.tsv` out of your commits and say in the message which cases change. The coordinator writes that file when joining.
- Smallest change that does it. No option, layer or line of output that no brief asks for.
- Measure before and after. A number has its count of runs. Say what is measured, inferred or a guess.
- Nobody can answer a question. Take the choice that is easier to undo, and say what you chose.
- Keep a foreground command near one minute: split suites, run them side by side, and put the rest in the background. Do not drop a check to save time.

## Use mitos on mitos
Build `mitos` from `origin/main` first, keep that binary outside of your checkout, and use it for your own questions about this source: `uses` before you change a name, `checks` for what a change needs, `ask --to` for whether one part leads to another. Build the Lean packages first. Keep `dogfood.tsv` outside of the repository, one line for each question: `question | first tool | mitos right, wrong, open or could not | seconds | what came after (nothing, grep, read) | why`. Write a line too when you chose `grep`, with the honest reason. Do not use `mitos` where it is no help only to fill the list. Send the counts and the three most useful lines in your last report.

## Names of routes (contract of the three HTTP parts)
- An HTTP operation is `METHOD /path`, such as `GET /api/v1/rules`. The method is in upper case, or `*` if the server takes each method. No host, no query, no fragment. A server writes no `/` at the end but for `/` itself. A client keeps one that it sends, and that request meets a route without it only as "can be".
- `{}` is exactly one part of the path whose text is not known (a parameter of a server, a value of a client). `{**}` at the end is one or more parts (Go's `{x...}` and `/prefix/`, a gateway's `**`).
- A part that is only partly known, such as `v${n}`, is unknown as a whole at a client: write `{}` only if the value cannot have a `/` in it, or if it is encoded (`encodeURIComponent`). Otherwise the call is a hole.
- Parts are written decoded (`a:b`, not `a%3Ab`). One whose decoded text has a `/` is `{}` at a client and a hole at a server.
- **Known means known.** A text, a method, a caller or a router is known only by a form that the reader understands completely. All else is a hole with its place.
- `{prefix}` as the first part, such as `GET /{prefix}/api/v1/rules`, is zero or more parts that are only known at run time (a path prefix, a base URL, the folder of a relative URL). Only a client writes it. The parts after it are read as usual, and it never meets a route surely.
- A client may write `{}` for a whole part that is not encoded. That its value has no `/` and is not empty is an assumption, and is documented.
- A hole about HTTP leads only to HTTP operations, so it opens no answer about gRPC.
- A client that sends prints `sends` from the function to its operation. A server prints `serves` from the handler to its operation, in the direction that gRPC has. Both keep the real place.
- The web part and the server part print what their own side writes. **Only the joining part decides if two operations meet**, in Lean, with a theorem.
- A gateway that turns HTTP into gRPC prints relation `forwards` from the HTTP operation to `package.Service/Method`.
- A call or a route that is computed is a hole of `sends` or `serves` with a place, and never silence.

## Parts
| Part | Branch, after `claude/epic-planck-qrgt2n-` | Owns |
|---|---|---|
| first | `cmd-first` | `cli/Main.lean`, `Commands/Options.lean`, how `use` and scopes are found |
| uses | `cmd-uses` | `Direct*.lean`, `Graded.lean`, `RuleBook.lean`, `Report.lean` |
| show | `cmd-show` | new `Commands/Show.lean`, new files in the readers |
| web | `cmd-http-web` | new files in `cli/readers/ts/` |
| server | `cmd-http-server` | new files in `cli/readers/go/` |
| join | `cmd-http-join` | new `cli/Cli/Route*.lean`, `cli/wiring/`, `Config.lean` rows, HTTP docs |

A change in a file of another part has to be small. Name it in the report. `Main.lean` and the skills in `cli/skills/` are shared: add your lines, and expect the coordinator to join them.

## Report
When a unit is pushed, and at the end: what works now, the commits, results before and after, the theorems with what they say, what is not done, findings, and the dogfood counts. Answer first, short sentences, under 60 lines. Then end your turn and wait. The coordinator may ask you to rebase or repair.
