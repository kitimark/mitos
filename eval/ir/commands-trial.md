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
