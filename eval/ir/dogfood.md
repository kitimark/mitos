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
| **TypeScript** Read `checkGrammarModifiers` and `isTypeRelatedTo` | 249 to find them, and then to read | `show` | 21,656 | 2 | **mitos**, one call. It prints 280 of the 418 lines of the first one |
| Who calls `checkGrammarModifiers` | 1,705 | `uses` | 2,944 | 4 | **mitos**: all 16 places, each with the function that it is in |
| Who can write `links.resolvedType` | 7,950 | `uses` | 3,862 | 5 | **mitos**: 21 functions with their lines, and no other field with a longer name. Writes are not marked |
| What `checkIfStatement` runs | 2,866 to read it | `ask --direct` | 2,341 | 4 | both: 14 names, with the five functions that it calls |
| What is in `checker.ts` | 199,480 for all functions in it | `outline` | 5,654 | 1 | **mitos.** It says that 2,083 functions are in `createTypeChecker`, and `outline checker.ts:createTypeChecker` lists them |

The same questions again after some of these things were changed, on the same `checker.ts` and on small projects (one run each, no measurement of agents):

| Task | Before | After |
|---|---|---|
| Read `checkGrammarModifiers` in `checker.ts` | "nothing is named" | the function: the first 280 of its 418 lines, and how to get the others |
| What is in `createTypeChecker` | not to be seen | `outline checker.ts` says that 2,083 functions are inside. `outline checker.ts:createTypeChecker` lists them, 168 a page, 16,184 characters, in 2 seconds. `outline checker.ts:20000-20400` has the 24 of these lines |
| In which function is each line of `rg` | `createTypeChecker` for all of them | the function inside of it that has the line |
| `ask start --in k/a.cpp` for a function with a `std::vector` and a `std::string` | 45 names, 44 of them of the C++ library | 1 name, and one line that says that 44 more have no file here |
| An answer with more than 200 names | nothing | `next:` with `--direct`, `--to` and `--in`, filled in for this question |
| `rg -n word a.go \| mitos at a.go` | refused, with a hint | the functions |
| `ask utils/url.mergePath --back` in hono, cut at 300,000 facts | 906 names and thousands of reasons | one line that it was cut, the 10 names that the code writes, 896 as a number, and `next:` with `mitos uses`: 2,032 characters |
| Which use is a write | not said | not said, see below |

**What it needs to say which use is a write.** Each reader knows it, and none says it: the steps have a `store`, but a use of a field is a `Ref` with a name, a place and no more. So each of the three
readers has to put a second word beside `uses` there, such as `writes` (the left side of `=`, `+=` and `++`, a field in a literal, and what takes the address, which can write). Then `Ir/Facts.lean`
has to hand it on as its own relation or as a mark of the link, the kept facts have to hold it, and the answer shows it. An address and a field of a library stay "can be a write". That is a change in
three readers and in the format between them, so it is not done here. To guess it from the text of the line would be wrong for `a.f[i] = 1`, for two fields in one line and for a call over two lines.

Beside the table: `ask is_def_eq_core --to instantiate_rev` in Lean gave a way of 3 steps with the line of each in 0.7 seconds and 660 characters. That is the question for which rg has no answer.

**What is good enough today:** `uses`, `show`, `--direct` and `--to` in Lean's C++, and `uses`, `show` and `--direct` in Go.

**What stands in the way, by what it costs a person**

- A walk in a compiler leads to a third of it or more, and that is mostly true. The short ways to ask are `--direct`, `--to` and `--in`.
- `uses` of a field does not mark who writes it.
- A walk over Go's compiler takes 7 GB and more, so two at once do not fit into 16 GB.
- Of the 48 stored questions about Go, the 34 `--direct` ones were asked again. 104 of 189 names are there and right, none is said to be missing, and no answer is complete. Before, 16 were complete, and 26
  names were known to be no users. There were two reasons. About 70 of Go's own test files of C need a
  header of Windows, macOS or `cgo`, and each of them opened each question about Go. That is repaired: C can only name a function of Go that has a symbol for it (`//export`), and for `walk.usemethod`
  72 of 74 reasons are gone. The two that are left are packages of Go that the reader calls broken, `cmd/trace` and `internal/trace/traceviewer`, likely since a file that `//go:embed` names is not there. So no answer
  is complete yet. The walks were not asked again: one took up to 11.4 GB.
- argo-cd needs 20 minutes for one question, also for a later one. For the one about an operation, 19 of them are the step `operations`: who sends and serves what.
  That step keeps what it found now, and the same question took 337 seconds (one run, by the one who repaired it).
- When `mitos` is stopped, a reader in Node that is busy goes on. Three of them ran for an hour here.

**Do large programs end now that the core stops after 20 million facts?** The limit is higher since then, so these numbers are of that day. One run each, 2 January 2027, 4 processors and 16 GB. Tests ran beside most of them, so the seconds are too high. Memory is the
highest sum of mitos and its readers, without Clang and without `go build`.

| Question | Seconds | Memory | The answer |
|---|---|---|---|
| redis, built: `ask aeProcessEvents`, the first question | 412 | 4.3 GB | 7 names that the code writes, 4,863 less sure. The event loop runs any handler, so a long answer is expected, and nobody can read it. Cut, and it says so |
| `ask dictAdd --back` | 814, and 337 after the repair below | 4.3 GB | 400 names that the code writes, 4,506 less sure. Cut, and too long |
| `ask aeProcessEvents --direct` | 134, and 15 after it | 2.0 GB | **right and useful**: 25 names with their lines, and it says that five calls of a value are not looked at |
| sqlite: `ask sqlite3_step`, the first question | 73 | 2.0 GB | 4,443 names. Not cut (7.6 million facts) |
| `ask sqlite3_step --to sqlite3VdbeExec` | 71 | 2.1 GB | **right and useful**: 2 steps, each with its line |
| argo-cd: `ask NewApplicationDiffCommand`, the first question | 1,350 | 7.6 GB | 3 names that the code writes, 9,274 less sure. Cut |
| `ask ApplicationService/List --back` | 1,220 | 4.1 GB | 7 names, and the commands that call it through a client are not there. Cut, and it says so |
| TypeScript: `uses checkGrammarModifiers`, the first question | 64 | 2.9 GB | **right**: 16 of 16 places |
| `ask scanner.createScanner --back` | 1,158 | 4.7 GB | 3,253 names that the code writes, 8,202 less sure. Cut, but late: after 80 million facts, and it was solved twice, 9 minutes each |

So each one ends, and where it is cut it says that more can be missing. What helps an agent in such a program is `uses`, `--direct` and `--to`. A walk without an end is too long to read, and nobody checked its less sure names by hand.

**Why redis did not end before.** To ask make what it would do (`make -n`) makes `src/Makefile.dep` again, so each reading found a changed file and read all again, and after three times the answer was
lost. The reader puts the file back now, and files that do change each time are an open place and no failure. `lake` puts Lean's own `clang` first, which has no C++ library, so the reader takes the next
one that is whole.

**Repaired on the way:** `ask --direct` from a function inside of a function in TypeScript said "nothing" and "missing: none", which was wrong: the names in it were kept under the outer one. A method of C++ with an overload was not found by its name ("nothing is named T.check. Named alike: T.check"). A direct call of one was graded as if it went through an
interface. And the value of a field in its class was put at that line of the wrong file.

# Can `mitos impact` say which suites to run again?

2 January 2027, one run each. Five real changes, and for each the suites that are known to have turned red by it. Two narrow changes with a fault put in on purpose, to see what turns red: the reader for C answers
nothing, and the rows of JavaScript are gone. All 61 suites take 59 minutes one after the other, 19 of them `Coverage`.

| Change | Red | `impact` names | Of these it calls directly tested | With a record: suites | minutes | red ones lacking |
|---|---|---|---|---|---|---|
| 05db09ff, `Cli/Names.lean` and more | GoBroken, Names | 60 | 2, none of the red | 39 | 51 | 0 |
| eee41d31, `Ir/Carry.lean` | Pages | 60 | 8, with Pages | 52 | 58 | 0 |
| 018267b2, `Ir/Only.lean` | Programs | 60 | 4, none of the red | 42 | 56 | 0 |
| bbc9ebe1, `Ir/Solved.lean` | Sends, Pages, GoBroken, First | 60 | 4, with Pages | 42 | 56 | 0 |
| f13f0a02, `Ir/Run.lean` | First | 60 | 6, none of the red | 51 | 58 | 0 |
| only `readers/c` | 6 suites, by the fault | all but a few | 6 | 11 | 30 | 0 |
| only `Rows/Script.lean` | 4 suites, by the fault | all but a few | 4 | 18 | 38 | 0 |

**Today: run all.** Each red suite is in the list, but so is nearly every other one, so it saves no minute. That is right for what `impact` knows: a suite starts `mitos` as a program, and the
one link in `mitos.toml` says that each such suite can come to all of `main`. The short list, what a test calls in its own process, has 2 of the 9 red suites. Nobody should run only that.

**With a record** of what each suite asks: its commands, whether something was walked or only named, and the languages that were read. A small program in the place of `mitos` wrote it down in one run of
the suites. A suite is then needed if it uses a command that the change reaches, and the kind and the language fit. That leaves out 9 to 22 suites for a change in the core, and they are the quick
ones: 1 to 8 minutes of 59. For one language it is about half.

**What it does not show.** The record is from one state and the changes are from others. I said by hand which change is of one language or only of walks. The faults are coarse: a small one can turn other
suites red. `Coverage` was not run with the faults.

**What would bring more, in this order**

1. **`Coverage` in parts, one for each language.** This is done: `CoverageTs`, `CoverageGo`, `CoverageC` and `CoverageLean`. One after the other, with four cases at a time, they took 11, 2, 2 and 1 minutes on a
   machine with 4 processors (one run). So a change in `readers/c` needs one of these 15 minutes. CI runs them beside the other suites, in a lane of their own.
2. **The record, made by the suites themselves**, is not built: each run of CI would have to keep it, and for a change of the solver it names every suite again.
3. **Which functions ran in each suite.** Only that can help for the solver, and perhaps little: nearly each walk runs all of it. Lean has no such record for compiled code, so somebody would have to build it.

The whole run before a merge stays, and a shorter one is only for the first look.
