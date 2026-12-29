# Dogfood: `mitos` for the refactor of `cli/` (slice `dl`, revision a93d300d)

All runs are at the root of the checkout, with `M=cli/.lake/build/bin/mitos`. The first question took 3.4 s, each one after it 0.2 s.
`grep` is `grep -rnw <word> --include=*.lean cli/Cli cli/Main.lean cli/Mitos cli/CliTest`.

## 1. Both asked, and compared

| # | What I needed | `mitos` | `grep` | Better |
|---|---|---|---|---|
| 1 | Who calls `Wired.walk`, because it changes | `uses Wired.walk`: 2, `COMPLETE`. Right | 22 lines for `walk`, 2 of them calls | mitos |
| 2 | Who needs `Config.keys` (the odd edge from Table to Config) | 2, `COMPLETE`. Right | 29 lines for `keys`, most about hash maps and tables | mitos |
| 3 | Who uses `mark`, which becomes public in a split | 3, `COMPLETE`. Right | 43 lines | mitos |
| 4 | Who uses `begin` | 3, `COMPLETE`. Right | 6 lines, 3 of them text | mitos |
| 5 | Who uses `givenOf` and `givenText` (what pulls `Wired` into `Show`) | 2 and 4. Right. One row has no line of code (bug 5) | the same places, with the line | the same |
| 6 | **Each line** that uses `onePoint` | 5 users, `COMPLETE`. Line 142 is not there: it is in `wired`, which is listed with line 87 only | 7 lines, all of them | **grep** |
| 7 | **Each line** that uses `shownState` in `Wired.lean` | 2 (lines 190, 240), `COMPLETE` | 7: 43, 190, 192, 194, 195, 196, 240 | **grep** |
| 8 | Who uses `hasWord` | 7 rows and `OPEN`, for a `#guard`. It does not show line 61, `#guard !hasWord ...` (bug 1) | all 11 lines | **grep** |
| 9 | Who uses `unique` | 16, `COMPLETE` | 34 lines, with the uses that one function has more than once | mitos to know who, grep to edit |
| 10 | Which file imports `Mitos.Views`, because it is deleted | `uses Mitos.Views`: "nothing is named". `uses cli/Mitos/Views.lean`: **"COMPLETE. Nothing uses it"** (bug 3) | 4 imports and the row in the README | **grep** |
| 11 | What `Lead.lean` takes from `Wired` | `uses Cli.Wired --in cli/Cli/Lead.lean`: 2 functions, 5 lines, also lines where only a field is used | 2 lines, those with the type in their text | mitos |
| 12 | Is the name `Cli.Command` free | It is not (`Ci.lean:18`), and 22 use it | the same with `structure Command` | the same. I asked neither at first, and the split had a clash of names |
| 13 | Who uses `alike` | 4 users, `OPEN` because of files elsewhere | 11 lines. 6 are a local variable or text | mitos |
| 14 | Who uses `Cli.word` | It says that there are two, `Cli.Ci/Cli.word` and the one of `Direct`, and has 3 for the first | does not tell them apart | mitos |
| 15 | Who uses `holesOnce` | 1 (`holes_eq_once`), `COMPLETE`. The compiled `complete` runs it by `csimp`. The README names this limit, the answer does not | 3 lines and the comment that says it | grep |
| 16 | Who uses the field `Walked.given` | 4, one of them without `.given` in its text near it. `OPEN` for `#guard`s | 25 lines for `given` | mitos |

mitos better: 8 (1-4, 11, 13, 14, 16). grep better: 5 (6, 7, 8, 10, 15). The rest depends on the question, or is the same.

## 2. Only one of them could answer

| What I needed | Which | Right and enough? |
|---|---|---|
| Does `Wired.lead`, `reply` or `Wired.direct` start a process | `mitos ask Cli.reply --to Cli.sh`: `NO` in 0.2 s, and `YES` in 2 steps for `wired` | Right. It is not enough for "has no effect": `Wired.direct` reads files, and `--to IO.FS.readFile` says "nothing is named" |
| What `Wired.direct` takes from `Wired.lean`, to cut the file | `mitos ask Cli.Wired.direct --in cli/Cli/Wired.lean`: 7 names | Right. This gave the cut into Start, Names and Walked. I would like it for a whole file |
| Which Lean file no check builds | `mitos doctor`: `cli/Mitos/Search.lean` | Right. The best answer of the day: nobody had seen it |
| Which tests to run for `Wired.lean` | `mitos checks`: 1 check, 8 files | Right, but `lake --dir cli test` is all 30 suites. It cannot say which suite |
| Which test reads the folder `Cli/` as text (`Skills.lean:53`) | `grep readDir` | Right. mitos lists the check only because of `reads` |
| What a commit changed, where a comment begins, what a doc says | `git diff`, `sed`, `grep` | mitos is not for this |
| Did the move change a definition | `tests-same.lean` | mitos has no such question |

Counted by hand: about 45 questions to mitos and about 40 to grep or sed. I read each of the files that I split as a whole, with `cat`.

**Is an answer closed?** Every fourth of 734 names of the shell and the core (`open.py`): 73 `COMPLETE`, 110 `OPEN`, 1 not unique. With `--in cli/Cli`: 99 and 84.
All 84 are open because a file has a `#guard`, an `example` or a `#print`. Without `--in`, files that are not built open it too: 173 for `Cli.lines`, and none of them can import a file of `cli/Cli`.

## 3. Bugs, each with a run

1. **A false `COMPLETE`: a `!` before the name hides it** (`Cli/Code.lean:50`). `bash bug-not.sh $PWD/$M <new folder>`: a test has `if !Ready() {`, and `mitos uses Ready` says
   `COMPLETE`, exit 0. With `Ready() == false` it is `OPEN`. `wordChar` has `!` and `?`, because a name of Lean can end with them. Real Go code, and a common form.
2. **A false `COMPLETE`: a Go module at the root whose path ends in a word with a dot** (`Cli/Direct.lean:79`), such as `example.com/nats.go`. `bash bug-root.sh $PWD/$M <new folder>`:
   `mitos uses Conn.Close` has no `Stop`, which calls it through the interface. With the module `example.com/nats` it is there. `parts.head?` is `nats` and not `nats.go`, so the
   program takes the name for one of a library and does not ask for the interface. The same for a tab after `module` in `go.mod` (`Direct.lean:59`).
   Bugs 1 and 2 have a repair of 4 lines, with a `#guard`: `fix-direct.patch`. With it both are right, and the suites Direct, Uses and Lean pass (619 checks).
3. **"COMPLETE. Nothing uses it" for a file that four files import.** `$M uses cli/Mitos/Views.lean`, and `$M ask cli/Mitos/Views.lean --back`. A file is a name only for its `#guard`s, so
   the answer is about these and does not say so. Before a file is deleted this is the worst answer. It should list the imports, or refuse the name.
4. **`COMPLETE`, and the other lines of the same user are not there** in Lean. `$M uses Cli.onePoint` (142) and `$M uses Cli.shownState` (192, 194, 195, 196). The README says that a user has one line. The skill (line 13) and
   `--help` say it only "of Go", so an agent that edits Lean does not know.
5. **A row loses its line of code if the name is after column 140.** `$M uses Cli.givenOf`: `240 Cli.Wired.walk` and nothing behind it. `Code.line` cuts first, and `Direct.text` then looks for the word (`Direct.lean:232`).
6. **A row that is named `lean`.** `$M uses Cli.hasWord`: `59 lean   #guard ...`. `bare` (`Direct.lean:227`) takes the file name `cli/Cli/Code.lean` for a name in `cli/Cli/Code`.
7. Small: the word that is searched for a file is its ending. `$M uses cli/Cli/Repo.lean` prints all lines with `lean` (62 files more). And "and 167 more (--all) is not built".

The bugs of the first round that I ran again are all still there: `checks-bugs.sh`, `scripts-bugs.sh`, `core-bugs.sh`, `ign.sh` and six cases of `fake.sh` give the same results.

## 4. Did it help?

Yes, for who uses a thing and for what a function reaches. In 0.2 s it gave what takes minutes with `grep` for a short word, and it was never wrong about who uses a Lean declaration.
Not for the edit itself: there each line counts, and `grep` gives that. And a move of files is about modules, which mitos does not know as things.

## 5. What it needs so that I ask it first in a refactor

1. **Each line, not each user** (4). The index of Lean (`.ilean`) has each place, and the reader loads it already. Then an edit can go down the list.
2. **`#guard` and `example` read from the same index**, so that they are uses and no holes. It would close most of the 84 of 183 answers.
3. **Modules as things**: who imports this file, what does this file take from that one, and which import is not needed. That is the whole question of a split.
4. **Names of libraries as goals**: `mitos ask 'Cli.Reply.*' --to 'IO.*'`. With a `[[rule]]` this is the rule of the layers, "a pure file does no IO", with no new tool.
5. **A folder that is not built is left out if its package cannot see this one.** The lakefiles say so already.
6. **`mitos same <old> <new>`**: the declarations that differ. `tests-same.lean` is 50 lines and was the most useful tool of this work.
7. `checks` says which suite, when a test driver has names for them.
