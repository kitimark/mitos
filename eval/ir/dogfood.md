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
