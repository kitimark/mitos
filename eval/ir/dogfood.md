# Twelve tasks, with rg and sed and with mitos

Done on 1 January 2027 on this repository, etcd-io/raft (`2acdff9`) and honojs/hono (`120a571`). One run each. The steps with `rg` and `sed` were picked by the one who also built the
commands, as what an agent does that does not know the lines. So they are a guess, and the sums are no measurement of agents.

| Task | rg, sed: calls | characters | mitos: calls | characters |
|---|---|---|---|---|
| Read `directOf` and two functions beside it | 3 | 4,904 | 1 | 4,763 |
| Who uses `Took.said`, to rename it | 2 | 4,189 | 1 | 339 |
| What is in `CliTest/Kit.lean` | 2 | 5,452 | 1 | 4,267 |
| Read the function at `Uses.lean:187` | 2 | 3,315 | 1 | 2,448 |
| Read `raft.Step` | 3 | 7,176 | 1 | 10,232 |
| A new signature for `raftLog.append` | 3 | 4,475 | 1 | 1,312 |
| Who calls and who implements `Storage.Term` | 3 | 3,890 | 1 | 865 |
| Where `MsgReadIndex` is handled | 3 | 2,156 | 1 | 307 |
| A misspelled name, `becomeLeadr` | 3 | 1,807 | 1 | 1,850 |
| Read `Context.json` and its type | 3 | 3,887 | 1 | 2,221 |
| Who uses `mergePath` of `utils/url` | 2 | 1,158 | 1 | 1,235 |
| What is in the trie router, and read `insert` | 2 | 5,201 | 2 | 1,722 |
| **All** | **31** | **47,610** | **13** | **31,561** |

**One call was enough** in 11 of 12. In the first run it was 9, and three answers were at fault, which then were repaired: `uses Took.said` listed six lines of a local variable with that
name, `uses raftLog.append` hid 15 places behind `--all`, and `uses Storage.Term` did not name the implementation. The table has the run after the repair.

**Where rg was better or as good**

- Fewer characters in three: `raft.Step`, where its range ended 41 lines before the function did, the misspelled name, and `mergePath`, where it mixed two functions of that name.
- `MsgReadIndex` began with `rg` in both. A word that is no name of a declaration, a text or a file of settings is for `rg`.
- What is in a file: one `rg` for the heads of declarations is often enough, and it costs less than an outline with signatures.
- The first question in a project: a reader has to be built and the code read. In hono the first `uses` took 26 to 31 seconds, and a later one 1.4. `rg` needs nothing.
- `mitos ask` on hono did not end in 100 seconds, so there only `uses` and `show` are of use today.

# Six harder questions

The same day, one run each, and again with steps for `rg` and `sed` that the builder picked: here those that a right answer needs. Time is on a quiet machine with 4 cores: the first question
after the reader has read the project once, and the same one again.

| Question | rg, sed: calls | characters | mitos: calls | characters | seconds | Who was right |
|---|---|---|---|---|---|---|
| raft: does `RawNode.Step` lead to `raft.becomeLeader`? | 4 | 2,377 | 1 | 721 | 0.8, 0.1 | both. One step of mitos shows a line of a log, `raft.go:1109`, and the call is at 1265 |
| raft: a new signature for `raft.send` | 2 | 23,447 | 1 | 1,449 | 0.3, 0.2 | both, but other types have a `send` too, and with rg each line has to be told apart |
| raft: who can return `ErrCompacted`? | 2 | 2,870 | 1 | 1,406 | 0.7, 0.3 | both for who names it. Who only passes it on is in neither answer |
| hono: a new signature for `Router.match` | 4 | 12,805 | 1 | 3,322 | 2.5, 1.4 | mitos has six implementations and the users, and one row too many (`this.match = match`) |
| hono: which handler serves `GET /stream`? | 1 | 1,261 | 1 | 851 | 0.8, 0.8 | **rg.** mitos says that nothing has this name |
| mitos: can `showNamed` come to `Ir.solved`? | 5 | 14,403 | 1 | 141 | 12.5, 3.1 | mitos says no, for what was read. rg can only fail to find a way |

**Where mitos was wrong or too slow**

- No route of hono is seen, in its own repository or in a program that imports it: there is no row for its routes, only the remark that it serves something. A program that imports it now gets
  "it is not known" with that place. In hono's own repository the answer still says "nothing is named", which is wrong.
- `ask ErrCompacted --back` said that nothing has this name. Repaired: it gives the answer of `uses`.
- Library code of hono stood under "in tests", because only its tests import it. Repaired for TypeScript.
- The first question after a change of the reader took 87 seconds in hono while the suites ran beside it. Nobody waits for that. A walk there did not end in 100 seconds.
- Nine stored cases ended with "2 things are named target", because a name that only the core makes counted as the second one. Repaired.

# Changing a compiler: fifteen tasks

Done on 2 January 2027 on Lean's C++ (`src/`, 83 files), Go's `cmd/compile` (`f5502b77`) and TypeScript's compiler (`050880ce`), with the new readers. One run each, by the one who builds the reader
for C, who also picked the steps for `rg`. So this is no measurement of agents. 4 processors and 16 GB. Seconds are for a later question, since the first one reads the project: about 60 in Lean's
C++, 60 to 90 in Go. Other runs went on beside some of them, so the times are too high rather than too low.

| Task | rg, sed: characters | mitos: command | characters | seconds | Which one helped |
|---|---|---|---|---|---|
| **Lean** Who calls `type_checker::check`, to change it | 1,564 | `uses` | 2,873 | 1.5 | **mitos.** It tells the two overloads apart, and `check(` is in other names too |
| Who can write `m_eager_reduce` | 510 | `uses` | 1,013 | 0.6 | both. rg has the two comments too. mitos does not say which use is a write |
| What runs when the kernel checks a definition | – | `ask` | 4,705 | 56 | **neither.** 2,662 names. It is true: `reduce_native` runs the interpreter, and that can run everything |
| The same, one step | 3,508 to read two functions | `ask --direct` | 3,347 | 31 | both |
| Which functions does a diff touch | 382, with two names in the heads of the hunks | `impact` | 993 | 66 | both for the names. Only mitos says which program changes. It stopped the walk after 60 seconds |
| **Go** A new signature for `mkinlcall` | 394 | `uses` | 919 | 58 | both: one caller |
| Who can write `ir.Func.Pragma` | 7,366 | `uses` | 4,079 | 19 | **mitos.** Other types have a `Pragma`, and it leaves them out. Writes are not marked |
| What `ssa.Compile` uses | 3,486 to read it | `ask --direct` | 3,515 | 27 | rg and sed: reading it is as short |
| Read `ssa.Compile` and `mkinlcall` | 255 to find them, and then to read | `show` | 7,989 | 1.2 | **mitos**, one call |
| Does `walkExpr1` come to `LookupRuntime` | 5,203 for its places in `walk` | `ask --to` | – | – | rg. mitos was stopped after 240 seconds: the machine ran out of memory, with another walk beside it |
| **TypeScript** Read `checkGrammarModifiers` and `isTypeRelatedTo` | 249 to find them | `show` | 352 | 4.7 | **rg.** mitos says that nothing declares them |
| Who calls `checkGrammarModifiers` | 1,705 | `uses` | – | > 657 | **rg** |
| Who can write `links.resolvedType` | 7,950 | `uses` | – | > 300 | **rg** |
| What `checkIfStatement` runs | 2,866 to read it | `ask --direct` | – | > 300 | **rg** |
| What is in `checker.ts` | 199,480 for all functions in it | `outline` | 5,630 | 0.7 | neither: mitos has only what stands outside of `createTypeChecker` |

Beside the table: `ask is_def_eq_core --to instantiate_rev` in Lean gave a way of 3 steps with the line of each in 0.7 seconds and 660 characters. That is the question for which rg has no answer.

**What is good enough today:** `uses`, `show`, `--direct` and `--to` in Lean's C++, and `uses`, `show` and `--direct` in Go.

**What stands in the way, by what it costs a person**

- TypeScript's compiler gets no answer at all. The reader works out again what each of its files imports from one file that exports everything (`facts.ts`).
- `show` and `outline` do not know a function inside of a function. In `checker.ts` that is nearly all of it: 53,000 of 54,434 lines are in `createTypeChecker`.
- A walk in a compiler leads to a third of it or more, and that is mostly true. The short ways to ask are `--direct`, `--to` and `--in`, and the long answer does not say so.
- `--in <file>` lets through what has no place, such as functions of the C++ library: 974 names in `type_checker.cpp`, and 72 of them are of the kernel.
- `uses` of a field does not mark who writes it.
- A walk over Go's compiler takes 7 GB and more, so two at once do not fit into 16 GB.
- When `mitos` is stopped, a reader in Node that is busy goes on. Three of them ran for an hour here.
- `rg -n word <one file>` writes no file name, and `mitos at` refuses it. It says what to do (`rg -nH`).

**Repaired on the way:** a method of C++ with an overload was not found by its name ("nothing is named T.check. Named alike: T.check"). A direct call of one was graded as if it went through an
interface. And the value of a field in its class was put at that line of the wrong file.
