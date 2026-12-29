# Session `design`: do the bugs of `cli/` come from missing proofs or from a wrong abstraction?

The owner's question: "I am thinking about whether these bugs came from uncovered proofs or a bad abstraction. Investigate following the principle
skills, probe, measure, and think about the proper abstraction design for this project. What could it be?"

Read `COMMON.md` for the setup, the attribution rules and who owns which files. **This session investigates. It opens no PR and edits no file of
the sessions `readers`, `ask` and `checks`**, which fix the same bugs now. Work in copies. Their open PRs are evidence too: see how each bug was really fixed.

## What is known
- `why/bugs.md`: 57 wrong answers, each reproduced or traced earlier, with the place where it went wrong. Tested code: a93d300d. "Where" is a reading of the code: check it.
- All 62 theorems of `cli/` that the count `^(private |protected )?theorem` finds are in `cli/Mitos/`. `cli/Cli/` and the readers have none (`cli/proofs/` was not counted).
- The core assumes `Part.True`: each true link of a relation that was read is in `links` or under one of `holes` (`cli/Mitos/Ledger.lean`). Who prints
  "I read this relation" says so without evidence.
- **Experiment on the real Go reader**, `round1/go-bugs.sh`, one run, 14 wrong cases and a control:

  | Variant | Now right | Output on etcd (46,740 lines) |
  |---|---|---|
  | today | 0 of 14 | |
  | A: an expression that `of` does not know is a hole (`round1/go-closed.diff`) | 2 | same number of lines |
  | B: each function that is named as a value, and some names of gRPC, is used by a rule or is a hole (`why/B.py` patches a copy of the reader) | 3 | same number of lines, 0 leftovers |

  A and B together would cover 4. So "make unknown the default" is not enough by itself. B has a known flaw: one flag `used` for all rules, so a
  mention that one rule used counts for the other (`stored-RegisterService` stays wrong). Only the number of lines was compared, not the content.
  To test a patched reader: give `mitos` its own `XDG_CACHE_HOME`, let it build the reader once, and replace the file `reader` there.

## Hypotheses, to refute and not to confirm
1. Few bugs are in proved code, and most break a premise of a theorem. Then more proofs about the core find nothing, and the premise has to become something that is checked.
2. **Silence:** "I do not know" and "there is none" are one value (`none`, `[]`, `nil`, a default). Candidate: a result type that carries what was not understood, and a
   law that each item of the input ends as a fact, as an unknown, or as "does not matter, because". In Lean this law can be proved for a parser without a model of the world.
3. **Identity:** names, places, groups and commands are strings, and two things get one name. Candidate: a type for each, made in one place, with injective printing.
4. **Evidence:** a kept result (a pass, reader output) does not say what it depends on. Candidate: a result carries its inputs, and is used again only for the same.
5. **Claims:** "this command stands in for that one" is decided from text, not from what each one establishes.
6. Some bugs fit none of these. A plain missing rule or a test may be the honest answer.

## What to do
1. Sort all 57 by root cause with a rule written down first. Have a second agent sort them without your labels, and report how often you agree. For each: would a proof have found
   it, of which statement, and would the type have made it impossible? Say "neither" where that is true.
2. Test the premise with something that could prove it wrong. Look at closed `cli` bug issues and fixes in the history that are not in the table, so that the classes are not fitted to it.
3. Build two or three competing designs small, on real code: at least one in a Lean file of the checks side (targets, `mitos.toml` or the CI scripts) and one in a reader.
   Measure for each: bugs of the table that go away without a rule for that bug, needless `OPEN` on this repository and on a real Go project, lines changed, and
   whether the law is proved about the function that runs. A design written with the bugs in view is not evidence that it finds new ones: hold some bugs back, or look for new ones with it.
4. Recommend one design, the smallest that carries its weight, with what it does not solve. Say what the three running stacks should change, if anything, and in which order.

Principles to follow (the `pstack` skills `principle-*`, if they are there): attack the premise, fix root causes, model the domain, type system discipline, boundary discipline,
foundational thinking, exhaust the design space, explain the number, prove it works, subtract before you add, laziness protocol. This is an experimental project: a design that costs
more than the bugs is a wrong answer.

## Result
Push the report `design/REPORT.md` (at most two pages, answer first) and the prototypes under `design/` to the branch `claude/cli-design-probe`. No PR. Final message: the answer in a few
sentences, the table of bugs by cause with counts, the numbers of each prototype, and the decisions for the owner.
