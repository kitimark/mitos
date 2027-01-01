Read .claude/skills/pstack/skills/poteto-mode/worker.md before anything else. Then read cli/Ir/README.md, CLAUDE.md, and cli/readers/README.md as far as you need it.

GOAL (of the whole run): the owner wants Mitos to adopt the new core language (the IR in cli/Ir) completely. Every old reader is replaced by a small one that only translates, C and C++ are added, and Mitos can then study itself and the compilers (Lean, Go, TypeScript, Clang). Breaking changes are fine. Code that nobody needs any more goes. The project is experimental, so keep process light.

HOW WE WORK
- Integration branch: claude/epic-planck-qrgt2n-ir. You start from it and push ONLY to your own branch (named below), early and often, because this machine is temporary. Merge the integration branch into yours when the coordinator says that something landed, or when you need it. Never rewrite history that others use. No PR, no issue, no comment on GitHub: the coordinator opens the PR stack.
- Parallel sessions own other parts. Do not edit their files: 
  core (cli/Ir/{Basic,Mean,Check,Found,Solve,Fast,Library,Symbol}.lean) = the coordinator's machine; the contract gets decls, refs, gaps, asked, symbols, needs and the step `store` in the next commits there, so merge the integration branch again before you rely on Basic.lean.
  bridge (cli/Ir/Facts.lean, cli/Cli/**, cli/Main.lean, cli/CliTest except what tests one reader) = session "IR bridge"
  rows (cli/Ir/Rows/**, cli/Cli/Route*.lean) = session "IR rows"
  Go reader (cli/ir-go, later cli/readers/go) = session "IR Go"
  TypeScript reader (cli/ir-ts, later cli/readers/ts) = session "IR TypeScript"
  Lean reader (cli/ir-lean, later cli/readers/lean) = session "IR Lean"
  C and C++ reader (cli/ir-c, later cli/readers/c) = session "IR C"
  If you need a change in another part, write the smallest one in your own branch in its own commit and name it in your report.
- Dogfood: build mitos (`lake --dir cli build mitos`) and use `mitos ask/uses/show` and your own build of the new readers to study this repository and the compiler sources you need. Note what helped, what was wrong and what was missing, in three lines at the end.
- Trial scripts are in eval/ir (they need IR_WORK, a folder outside the repo; adapt them freely). The stored cases are in eval/coverage/cases, with today's results in eval/coverage/today.tsv.
- A wrong "no" is the worst result. An open answer with a reason is a right one. A fix is general, never shaped after one case. Never weaken or delete a case to get a better number.
- Run slow things in parallel and keep commands short; all checks still run.
- The repository is public. No names, emails, session links (claude.ai/code/...), model names or local paths in commits. Commit as `git -c user.name=Claude -c user.email=noreply@anthropic.com commit` and end messages with `Co-Authored-By: Claude <noreply@anthropic.com>`; leave out any Claude-Session line. Do not start paid trials with agents. Do not spawn more sessions.
- When you are done or really stuck, send the coordinator a report of at most 400 words with the send_message tool (its session id is in your first message): what works with numbers before and after, what does not, the last commit pushed, what others must change, and the dogfood notes. Also send a short note when something lands that others wait for. Keep going without questions to a person; take the choice that is easier to undo.

YOUR PART is in your first message. This file is deleted before the merge.
