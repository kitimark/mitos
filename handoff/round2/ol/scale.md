# Direct users at scale: `mitos uses` and grep against the compiler
Revision a93d300dba405e641cc7114fb6927d7907dce961, checkout `w/ol`, only `cli/` is built there.

**Method.** All 618 declarations with a place in the source of cli/Mitos, cli/Cli and cli/Main.lean. No sample, so no seed (only
the greps over the build folder are 30 random ones, seed 20261229). Asked by full name: `mitos uses <name> --json --all`, the same with `--in cli`, and
`grep -rnw --exclude-dir=.lake <last part> cli/`. The truth is `lib.py` over `env.jsonl` (types and values of all constants, tests included) and the
`.ilean` files. A user counts by declaration and file; a function after `where` counts for the function around it, as mitos shows it.
One run of each. The machine was shared with 7 other workers. Again: `scale_run.py`, `scale_grep.py`, `analyze.py` (output: `analyze.out`).

Kinds: 356 def/abbrev, 74 structure/inductive, 62 theorems, 1 written and 63 derived instances, 16 functions after `where` or `let rec`, 46 helpers of derived instances (`instReprX.repr`).

## mitos
| | whole project | `--in cli` |
|---|---|---|
| asked | 618 | 618 |
| COMPLETE | 341 | 346 (56%) |
| OPEN | 230 | 225 (36%) |
| error | 47 | 47: 46 helpers of derived instances ("nothing is named", nobody writes them), and `main`, which is ambiguous |
| ambiguous, right after the hint | 4 | 4 (`Cli.folderOf`, `Cli.word`, each twice) |
| true (user, used) pairs, without the 16 of bug 1 | 2809 | 2809 |
| listed | 2808 | 2808; the one other is the name clash below, listed when asked as `Cli.Run/Cli.plain`. So **0 missed** |
| files with a use in a `#guard` or other command | 64 | 64, all listed, none too much |
| extra users | 1 false | 1 false (`Cli.onlyBuilds`, below) |
| median / p90 / max time | 0.21 / 0.30 / 0.57 s | 0.21 / 0.29 / 0.55 s |
| JSON bytes, median / mean / max | 525 / 1864 / 52829 | 526 / 1379 / 30649 |

The first call took 3.8 s, because it reads the build. As text (`--all`): median 361 bytes, mean 1332, max 89866.
`main` asked as `cli/Main.lean/main` is answered right (COMPLETE, nothing).
mitos also lists 3 uses that only the source has, because `simp only [f]` left no trace in the proof: `Mitos.Answer.holes` in `has_link`, `Mitos.Ledger.silent` in `Accounted.mono`,
`Mitos.End.other` in `Takes.flip`. My walk over the terms alone misses these; the `.ilean` files have them.

**COMPLETE with a use missing: 8 of 346**, all of one kind (bug 1). None for a def, theorem, structure or instance.

**OPEN by kind** (`--in cli`): def/abbrev 47 of 356, theorem 37 of 62, structure 70 of 74, derived instance 62 of 63, after `where` 8 of 16.
**Why** (one answer can have more reasons): "has an example or a command, and it can use this without a name" in 183, the only reason in 102; a file that is not built in 116, the only reason in 40;
"has the word X in an example or a command" in 8. Files not built: proofs/Lts.lean 80 (needs Mathlib), readers/proof/Check.lean 56, examples/acme/.../Extension.lean 38, readers/lean 17.
Apart from bug 1, no OPEN answer lacked a use inside the built files.

## grep (`-rnw <last part> cli/`, without .lake)
39849 lines: 508 are the definition, 2428 name the declaration (or a field or constructor of it), **36913 (93%) are no use** (24422 in Lean files, 12491 in others). False lines for one name: median 3, max 1442 (`Cli.Files.of`).
**1041 of 2809 users (37%) have no line with the word** in the whole declaration: 677 of 1317 for structures, 166 of 166 for derived instances, 4 of 4 for the written one, 194 of 1244 for defs (`Mitos.Name` 50, `World` 18, `Marks` 17, `Takes` 13), 0 of 78 for theorems. 480 of 618 names have each user on a line, 186 of them with no false line.
Bytes: median 951, mean 7442, max 176181. Median 3 ms. With `cli/.lake` as in the literal command (30 names): median 117645 bytes, max 1077689, 0.32 s.
In total grep prints 4.6 MB, mitos (`--in cli --json --all`) 0.78 MB.

## Bugs of mitos, each with a small project in `tries/`
**1. Serious: COMPLETE, and the use is missing, for a function after `where` (or `let rec`).** `tries/where/A.lean`:
```lean
def total (xs : List Nat) : Nat := go xs 0
where
  go : List Nat → Nat → Nat
    | [], n => n
    | x :: xs, n => go xs (n + x)
```
- `mitos uses total.go`: `COMPLETE ... Nothing uses total.go`, exit 0, and the JSON has `"uses": [], "complete": true` without a hint
- `mitos ask total.go --back`: `COMPLETE ... reached by nothing`
- `mitos ask total --to total.go`: `YES ... in 1 step`

All 16 such functions lose the function around them, 8 with COMPLETE:
`mitos uses` with `Cli.Walked.text.tree`, `Cli.readHeaders.go`, `Cli.closure.go`, `Cli.buildOf.go`, `Cli.work.steps`, `Cli.follow.go`, `Cli.Scripts.reach.go`, `checks.go`.
Cause: `Wired.direct` (cli/Cli/Direct.lean) folds each user with `code.whole` and then drops it if it equals `whole start`. That is right for a declaration and its own parts, and wrong if the start *is* the part.

**2. A false user.** `mitos uses Cli.onlyBuilds` lists `Cli.Strict.ofWords`, which does not use it (COMPLETE). `tries/else_eq/A.lean`: `uses first` lists `second`.
Lean shares the case split `first._sparseCasesOn_1`, and `isShared` (cli/readers/lean/Files.lean:517) opens it. But for `first._sparseCasesOn_1.else_eq` it looks only at the last part of the name. It should look at each part.

**3. OPEN without need: the most common reason.** The words of a command are looked up as last parts of names, and bound variables too. `tries/bound/A.lean`: a structure `S` with the field `n`, and `variable (n : Nat)`.
`mitos uses S` is OPEN ("A.lean has an example or a command, and it can use this without a name"). With `variable (k : Nat)` it is COMPLETE. The `.ilean` says that this `n` is a local variable. `example (n : Nat) : n = n := rfl` does the same.
A line `#print axioms t` also opens it, if `t` is about `S`. How many of the 183 this explains was not measured.

**4. Small: an exact name hides a private one with the same name.** `mitos uses Cli.plain` answers for the public one of Lake.lean and does not say that Run.lean has a private `Cli.plain`; `uses plain` lists both, and so does `Cli.word`, where both are private. The answer names the file.
Derived helper: for `Cli.Frame` the user is shown as `Cli.instInhabitedFrame.default`, not as the instance.
