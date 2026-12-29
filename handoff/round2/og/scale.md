# Scale: `mitos uses` and `grep -rnw` against the compilers, at a93d300dba405e641cc7114fb6927d7907dce961

Method. The truth is `go.json` (go/types) and `ts.json` (TypeScript 6.0.3), see `truth.md`. Targets: each function and method of `cli/readers/go` (181), and each top-level function, constant with a function,
method, accessor and field with a function of a class in `cli/readers/ts` (140). A closure counts as the function around it, imports are not uses, and a function that uses itself is counted apart.
For each target: `mitos uses <full name> --use grpc --json --all` (`scale_run.py` -> `runs.json`), the same with `--in <folder>`, and `grep -rnw <last part> <folder>`. Compared by `scale.py` (-> `scale.out`) and `grepcmp.py` (-> `grep.out`).
Each command ran once, on a machine with 8 workers on 4 cores.

## mitos, by pairs (target, function that uses it)
| | Go, all | Go, `--in` | TS, all | TS, `--in` |
|---|---|---|---|---|
| targets / errors | 181 / 0 | 181 / 0 | 140 / 0 | 140 / 0 |
| COMPLETE / OPEN | 181 / 0 | 181 / 0 | 0 / 140 | 96 / 44 |
| pairs that are true | 526 | 526 | 378 | 378 |
| COMPLETE, and a user is not in the list | 0 | 0 | 0 | 0 |
| OPEN, and a user is not in the list | 0 | 0 | 0 | 0 |
| users that are none, without widening | 0 | 0 | 0 | 0 |
| wrong line | 0 | 0 | 0 | 0 |
| targets (rows) that are widened to one signature | 4 (14) | 4 (14) | 3 (3) | 3 (3) |
| user listed only as one of another name (`of`), bug 1 | 2 | 2 | 1 | 1 |
| second row for a closure of a listed user, bug 2 | 16 | 16 | 0 | 0 |
| recursive target, own calls not listed or said | 16 | 16 | 11 | 11 |
| median time, s | 0.41 | 0.41 | 0.38 | 0.38 |
| output, median bytes (sum), JSON with --all | 662 (154235) | 676 (156769) | 3504 (765490) | 833 (136983) |
| the same as text without --all | | 354 (82716) | | 504 (82416) |
The first question of a checkout took 16 s (it runs the readers).

## Why OPEN in TypeScript
- Without `--in`, all 140: 22 places (two copies of 11) in `.agents/skills/statechart/` and `.claude/skills/pstack/skills/statechart/` load a module or take a member by a computed name. They have nothing to do with the folder.
  28 of them also have a Go file that is not read with the word of the name, though Go cannot use TypeScript (bug 3).
- With `--in cli/readers/ts`, 44: the packages are not installed (`node_modules` is not in Git), so what comes from `typescript` is `any`. The reasons do not say this (0 of 44 have the word `node_modules`).
  Proof, `tsdeps.py` on a repository with this folder only: without packages 98 COMPLETE and 42 OPEN, after `npm ci` 139 COMPLETE and 1 OPEN (`Out.name`), and no user missing in either.

## grep -rnw, by lines
| | Go | TS |
|---|---|---|
| lines | 3580 | 1918 |
| lines with a use | 784 | 484 |
| lines of a use without the word (missed) | 0 | 0 |
| the definition / an import | 181 / 0 | 139 / 41 |
| only in a comment or a string | 1617 | 577 |
| another thing with that name | 997 | 669 |
| other files (go.mod, package.json) | 1 | 8 |
| lines that are no use | 2796 (78%) | 1434 (75%) |
| targets with such a line besides definition and imports | 161 of 181 | 60 of 140 |
| median bytes (sum) | 832 (358952) | 601 (219564) |
| median time, s | 0.002 | 0.002 |
Worst: `values.of` 286 lines for 11 users, `reader.name` 232 for 23, `Names.of` 218 for 16, `Out.name` 183 for 2. grep gives lines and not the function around them, and never says that it is complete.
On these two folders each use writes the name, so grep loses none. It would lose a use through an interface or an inferred member, and none is here.

## Bugs, each with a minimal run (`mini/`)
0. **COMPLETE and a use is missing**, found by a minimal run and not by the 321 targets. `mini/gotest` has `f.go` with `func F() int` and `f_test.go` that calls `F`, and nothing else. `mitos uses F --use grpc` says
   `COMPLETE for direct uses ... Nothing uses srv.F directly.`, exit 0. `cli/README.md` says that a test with the word opens the answer. In `mini/gotest-control` two more functions, of which one calls the other, make it OPEN with the line of the test.
   Cause: `Wired.unread` (`Cli/Direct.lean`) looks only at files with an ending that a file with a link has, and the reader for Go gives the names without their file (`in`). So it needs a repository in which no Go code that is read has a link. Rare, but the answer is wrong.
1. JSON gives a user to the wrong name. `mini/go2`: `func user() bool { return run(odd) && run(even) }`. `mitos uses even --use grpc --json` has `ex.user` only with `"of": "ex.odd"`. Here: `mitos uses cli/readers/go.ownMethods --use grpc --json --all`
   has `reader.brokenHoles` only as a user of `reader.wantedIn`. The user is in the text, so nothing is lost for a reader of the text. `cli/README.md` says "A user is there once for each function that it uses".
   Cause: `Cli/Direct.lean`, `Wired.direct`, `seen` has the user and the line, but not the name used, and does not prefer the start.
2. Closures are counted as users of their own. `mini/go`: `mitos uses hole` says `2 use ex.hole directly`, `ex.owner` and `ex.owner.func1`. Here: `mitos uses cli/readers/go.reader.hole --use grpc` says 7, and 6 functions use it.
   `cli/readers/README.md` says that a function without a name belongs to the named one around it. Cause: the filter in `Wired.direct` drops the closure only if it has the same line as the first use of its owner. It is 16 rows for 12 of the 181 targets.
3. A Go file that is not read opens an answer about TypeScript. `mini/mixed`: `mitos uses web/a.link` is OPEN because `srv/f_test.go` has a variable `link`, and COMPLETE without that file.
4. Recursion is left out, and nothing says so. `mini/go`: `mitos uses fact` is COMPLETE with `main` only. Here: `mitos uses cli/readers/go.fits --use grpc` is COMPLETE with 1 user, and `fits` calls itself on 7 lines (8 calls). `cli/README.md` defines direct as "all that you have to edit with a new signature".
5. `uses` does not say that packages are not installed when that is the cause of OPEN (above). `mitos doctor` does say it.
