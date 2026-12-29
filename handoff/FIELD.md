# Session `field`: design a trial of `mitos` that anyone can run on private code, with any coding agent

**What the owner asked.** `mitos` is too early for production code. They want an experimental feature that runs a trial of it with other AI coding agents (Claude Code, Codex,
Antigravity and others), compares it with `grep`, `sed` and related tools, and says how to report an issue with evidence and a way to reproduce it, **without giving away private
source code**. This session designs it. It does not ship it.

Read `COMMON.md` for setup and attribution. The sessions `readers`, `ask`, `checks` and `design` change `cli/` now: edit none of its files, and prototype in copies.

## What we have
- **A trial done by hand** on this repository: `trial/{BASE,ARM,QL,QG}.md` are the briefs and the 24 questions, `trial/answers-*` the answers of both arms,
  `round2/{ol,og}/truth.md` what the compilers say, `round2/{ol,og}/scale.md` the same over 939 names, `round2/{lm,gm}/friction.md` what was hard with the tool.
  Four agents, one run of each: `mitos` 19 right, 3 partly, 2 it cannot answer; text search 24 right. Text read 333 against 644 KB, calls 94 against 55, time about 21 against 11 minutes.
  Over all names `mitos` missed no user apart from nested functions, and `grep` missed 1,041 of 2,809 in Lean. The bugs came from the friction notes and from comparing with the compiler.
- An earlier trial with ten agents: equally right, and **more** tokens with the skill (issue #1684, and the `TRIAL.md` that it links to). #1684 also has a rule for deleting the skill if it does not help.
- `cli/skills/` and `mitos setup`, which installs them. `mitos doctor`. The releases of `cli/get.sh`.
- `why/bugs.md`: 57 wrong answers. They are the test of the report format: could a stranger have reported each one without showing code, and could we have reproduced it?

## Questions that the design has to answer
1. **Shape.** A skill in plain Markdown that each agent can follow, a command such as `mitos trial`, or both? What is the least that works in Claude Code, Codex, Antigravity, Cursor and an agent that only reads
   `AGENTS.md`? Look up the current documentation of each. Do not write it from memory, and give the source.
2. **A fair comparison.** Separate contexts for each arm, the same questions, the order, who picks the questions on an unknown project, and which tools the other arm has (`rg`, `gopls`, `ast-grep`, a language server).
   Counts of tokens differ between providers: what can be compared at all? What is the smallest trial that a busy person will run, and what may it claim from one run?
3. **Truth.** Two agents that agree can both be wrong. What decides: the compiler, a language server, a change of a signature that has to break the build? A disagreement is the cheapest way to find a bug.
4. **Privacy.** Think through who learns what: the provider of the agent (it already sees the code, and `mitos` cannot change that: say so plainly, and never send the code to a second provider for the comparison), and
   the public tracker of this repository. Check at least: names, paths, module and operation names, text of errors and logs, commit ids, sizes and counts, hashes of names (they can be guessed), free text that an agent writes,
   and the shape of a graph. Compare *removing* what is secret with *only allowing* fields that cannot hold it. In a type without free text there is nothing to leak, and this project can prove such a thing.
5. **Evidence and reproduction without the code.** Candidate: the private evidence stays in a local folder, and what is shared is a small made-up project that gives the same wrong answer with the released `mitos`. A program
   makes sure that it runs, that the answer is wrong, and that it shares no name with the private code. What if no small case can be made? What is a report still worth then?
6. **Sending.** Nothing leaves by itself. A person reads the exact text and sends it. Where to: a public issue, a private security report, or only a file? What if a company does not allow either?
7. **Safety of the trial.** `mitos` builds readers, runs builds (`mitos run`) and writes `mitos.toml` and `~/.cache/mitos`. What does a trial run or write in a private project, does anything go over the network, and how is all of it removed? Check in
   the code and with a run, since people will rely on the answer.
8. **What it is for.** Which decision do the results serve, and what result makes the owner stop?

## What to do
1. Design two or three shapes and compare them. Recommend the smallest.
2. Prototype it enough to try: the text for the agent, the form of the report, and the check for names that leak.
3. Try it for real on a project that you treat as private: one from `cli/projects/`, or a public one from a package registry. Run both arms with separate subagents that see nothing of the other. Then let another subagent, which has only the
   report, reproduce the finding, and one more try to find out which project it was and which names it has. Report how both went. Only the agent that you are can be tried here: say so, and list what is untested for the others.
4. Take ten bugs of `why/bugs.md` through the form and count how many can be reported and reproduced.

Leave out what no trial has needed yet: no server, no telemetry, no account, no dashboard.

## Result
`trial-design/DESIGN.md` (at most three pages, answer first, with what is untested and what the owner decides) and the prototype beside it, on the branch `claude/cli-field-trial-design`. No PR and no issue. Give the list of small PRs
that would build it, in order, with what each needs from the running stacks. Final message: the recommendation in a few sentences, the result of the tries, and the decisions for the owner.
