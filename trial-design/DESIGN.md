# A trial of `mitos` on private code

**Answer.** Build one command, `mitos trial`, that prints plain instructions for whatever agent the person already uses. No skill, no server, no account.
The person pastes one sentence: *"Run `mitos trial start` and follow what it prints."* It works in copies, asks three questions of two agents that do not
know each other, lets the compiler decide, and ends with one short text. That text holds **choices from fixed lists and, if `mitos` was wrong, a small
made-up project that gives the same wrong answer**. It has no field for free text. Nothing is sent: the person reads the text and pastes it, or not.

**What the tries say about the purpose.** On six random questions in two projects both sides were right every time. So a trial like this will
mostly not show that `mitos` helps. What it can do is find wrong answers on code that we never see, and that part worked.

The prototype is beside this file: [`mitos-trial`](mitos-trial) (Python), the texts for the agents (`agent.md`, `text.md`, `mitos.md`, `question.md`), the
public words (`words.txt`) and ten `cases/`. Release under test: `cli-622027e60fff`.

## Shapes

| Shape | For | Against |
|---|---|---|
| Skill only | No code | Each agent has its own folder for skills, it changes the private repository, and nothing checks the report |
| **A command that prints the instructions and checks the report** | Any agent with a shell can do it, also one that only reads `AGENTS.md`. Nothing is installed in the project | The agent has to follow a page of text |
| A command that also starts both agents (`claude -p`, `codex exec`, …) | No copying of prompts | A program for each agent, with its own flags and permissions. `agy -p` ends with 0 even if an action was refused |

What the documentation of the agents says (read on 29 Dec 2026). **Only Claude Code was tried.**

| Agent | Skills in the project | A fresh context | What can stop a trial |
|---|---|---|---|
| [Claude Code](https://code.claude.com/docs/en/skills.md) | `.claude/skills` | [subagent](https://code.claude.com/docs/en/sub-agents.md), `claude -p` | [Sandbox is off](https://code.claude.com/docs/en/sandboxing.md) by default |
| [Codex](https://learn.chatgpt.com/docs/build-skills.md) | `.agents/skills` | [subagent](https://learn.chatgpt.com/docs/agent-configuration/subagents.md), `codex exec` | [No network, `.git` is read-only](https://learn.chatgpt.com/docs/agent-approvals-security.md) |
| [Antigravity](https://antigravity.google/docs/skills/) | `.agents/skills` | [subagent](https://antigravity.google/docs/subagents/), [`agy -p`](https://antigravity.google/docs/cli/headless/) | [No network in the sandbox](https://antigravity.google/docs/sandbox/) |
| Cursor (its documentation now leads to [Grok Build](https://docs.grok.com/build/agents-window/skills.md)) | `.agents/skills`, `.cursor/skills` | [subagent](https://docs.grok.com/build/agents-window/subagents.md) | [Network blocked](https://docs.grok.com/build/agents-window/agent/security/run-modes.md) |
| Only reads [`AGENTS.md`](https://agents.md/) | none | a new session by hand | not known |

`mitos` stops with an error if `.git` is read-only (tried with such a mount), so in Codex it should fail in the project itself. A copy in the temporary
folder should work there. If the agent has no network, the person runs `mitos trial start` in their own terminal and points the agent to
`<trial>/AGENT.md`. Both are conclusions from the documentation, not tries.

## The trial, step by step

1. **Questions.** Random functions whose name is in 3 to 40 files, or those that the person is about to change. `mitos` does not choose. "Which functions
   have to be edited if this one gets one more parameter?" Tests are left out, because `mitos` does not read them in Go. That favours `mitos`.
2. **Two sides, one after the other, same agent and model.** The text side may use all that is installed (`rg`, `gopls`, `ast-grep`, the compiler). The
   `mitos` side may too, but asks `mitos` first.
3. **Truth.** Agreement proves nothing. The judge adds the parameter in a third copy and builds: the compiler names each caller. A language server
   finds what both missed.
4. **What one run may claim.** *A wrong answer is a fact, also from one run.* "Faster", "cheaper" or "as good" is not: that needs many trials.
   Tokens are never compared between providers (Claude leaves cached input out of `input_tokens`, Codex counts it in). The form only has "less", "about
   the same" or "more" between the two sides of one trial.

## Privacy

| Who | Learns |
|---|---|
| The provider of the agent | What it always sees: the code that the agent reads. `mitos` cannot change that. The instructions forbid giving the code to a second provider |
| Module and package servers (Go, npm) | That somebody builds the readers of `mitos`. This happens on a made-up project, before the private code is read |
| Readers of a public issue | The text, the time, and **the account, which can show the employer** |

- **Allow, do not remove.** Removing secrets needs a list of them. Paths, half names, numbers and hashes of guessable names get through. So the form is
  17 choices from fixed lists. In all it can say about 43 bits, and an agent cannot write a sentence into it.
- **The made-up project is the only place where a secret could hide.** Each word in it is one letter, one letter and a digit, a number of up to two digits,
  or on a public list (the language, the standard packages that it imports, common tools, `mitos`). No comments, plain ASCII, 12 files and 120 lines at most.
  Paths and strings count as words. It is written from nothing and not cut down from the real code.
- **Left out on purpose:** names, logs, error texts, commit ids, counts, sizes and the graph. The notes of both sides stay in the folder of the trial.
- **What can still leak:** the shape of the made-up code, which kind of code was `near`, and which standard packages it imports. An agent that *wants* to smuggle
  something out can encode it. The check is against accidents, so a person still reads the text.

**If no small case can be made,** the form alone is still worth something: language, what `mitos` said, what was wrong, who decided, and which kind of code
was near. That says where to look, and how often it happens. It is not a bug report.

**Where to send it.** A public issue, or the file handed over by hand. Not a private security report: a wrong answer is not a vulnerability. If a
company allows neither, the result stays with the person.

## What it writes, runs and sends (checked with `strace` on Linux, Go code)

| | `mitos` in the project today | In a trial |
|---|---|---|
| Project folder | `mitos setup` writes `mitos.toml` and `.claude/skills` | Nothing. `git status` and `.git` stay the same |
| `.git` | `mitos-read`, `mitos-run`, `mitos-passed`, and **a copy of each untracked file that Git does not ignore. It stays after the file is deleted** | Only in the copies |
| Home folder | `~/.cache/mitos` (168 MB with three readers), caches of Go and npm | Go modules, and Go's own local counters in `~/.config/go`. The rest is in the trial |
| Network | Go and npm servers, when a reader is built | The same, on a made-up project. Then Go is offline: 0 connections while the private code was read |
| Runs | `git`, `go`, `node`; for Lean the project's own `lake`; `mitos run` runs any command that it is given | No `mitos run`. The agents may build the project |

`mitos trial remove` deletes the whole folder, 104 MB after the first try. `mitos` itself has no command to remove its files. Lean and TypeScript projects were
not traced. A trial sees only what is committed.

## What the tries showed

**Two trials, on Go packages treated as private** (`badger` v4.9.6, and `raft` v1.8.0 of HashiCorp). One run each, separate subagents of Claude Code.

| | Right | Seconds, text / `mitos` | Tokens, text / `mitos` |
|---|---|---|---|
| Trial 1 | 3 of 3 on both sides | 65 / 14 | 71,611 / 69,986 |
| Trial 2 | 3 of 3 on both sides | 12 / 14 | 78,504 / 73,562 |

The two sides ran at the same time, so the seconds are rough. Both `mitos` sides searched again with `grep`, since five of six answers were `OPEN`, and
tests were always among the reasons. In trial 2 the compiler judged all three answers. In trial 1 the text side had checked its own with the compiler.

**More questions without an agent.** I compared `mitos uses` with `gopls references` for 570 functions of the two projects,
without tests and without names that several functions share. No `COMPLETE`
answer lacked a user. Nine `OPEN` ones did, all in `raft`. The two that I opened are calls through an interface of the standard library, and the answer says
that it does not list those.

**One finding, from report to reproduction.** `uses X --in <file>` says `COMPLETE` and lists users from other files (D6, known, still in the release). I saw
it myself outside of the three questions, so the trial did not find it alone.

- A fresh agent judged it and wrote the case and the form in about one minute. The check refused one word, and the second try passed.
- **Another agent with only the text reproduced it** in under a minute. It guessed one thing: that the wrong part is the extra line, and not the word `COMPLETE`.
- **A third agent tried to find the project and failed.** It had the text and web search, and named no function, file or company. Its best guess had 5% and was
  wrong. It could derive Go, the agent, the release, and that all three questions were answered right. It took `--use grpc` for a hint at gRPC, which was wrong.

**Ten of the 57 known bugs,** drawn at random (K2 G3 T2 L4 L1 P5 K10 K1 D6 D3): **10 of 10** fit the form and reproduce with the release from a made-up
case that passes the check. **One of them, L1, first asked the wrong way round:** the answer was right, and the check still said that it was wrong. I saw
it only when a fix did not change the result. P5 had a `lacks` that could not fail. So the check cannot replace a reader who asks if question and truth belong together. Two more limits. I knew the causes, and a stranger has to find them. And bugs that need a certain machine or the CI of this repository
(such as X2) were not drawn and would be harder.

## Not tested

Codex, Antigravity, Cursor and every other agent. A person who is not the author. macOS. Lean and TypeScript as the private project (`start` picks questions
in Go only). A company's own module server. Whether an agent finds a case for a bug that nobody knows yet.

## What it is for, and when to stop

The results decide two things: whether `COMPLETE` can be trusted on code that is not ours, and whether the skills stay (#1684). Proposed rule, fixed before the first
trial:

- **A wrong `COMPLETE`, `NO` or `PASSED`** is fixed before anything new is built.
- **After ten trials by at least three people:** if `mitos` was better in fewer than three (right where the other side was not, or equally right and cheaper), delete
  the skills and end the trial.
- **Fewer than five results in 60 days:** delete `mitos trial`. Nobody needs it.

## Small PRs, in order

| | PR | Needs |
|---|---|---|
| 1 | `treeOf` keeps no copy of untracked files: `GIT_OBJECT_DIRECTORY` in the temporary folder. Tried by hand: same tree id, nothing written | `checks` owns `Passed.lean`, after its fix of P1 |
| 2 | `--in <file>` in Go (D6) | already in the list of `ask` or `readers` |
| 3 | The word check in Lean, with the theorem that each word of an accepted case is made up or public, and the ten cases as a suite | new files only |
| 4 | `mitos trial check` | 3, and `Main.lean` after the stack of `ask` |
| 5 | `mitos trial start`, `compare`, `remove` and the texts. `mitos --version`, because the program cannot say today which release it is | 1, 4 |
| 6 | The form as a type without text, and five lines in the README | 5 |

`check` alone already lets a stranger report a bug without showing code.

## The owner decides

1. **Build it at all?** My advice: 1 to 4 now. 5 and 6 only if at least one person outside agrees to run it.
2. **The numbers of the stop rule,** before the first trial.
3. **Is a public issue the only place** for a result? My advice: yes.
4. **Should tests count** in the questions? That is fairer to text search, and needs a reader that reads tests in Go.
