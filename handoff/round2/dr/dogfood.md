# Dogfood: slice `dr`, revision a93d300d

First question with `--use grpc`: 16 s. Each later one: 0.1-0.5 s. The Lean reader is in no Lake target, so in the checkout
`mitos` knows nothing of it. For the Lean questions I copied both files into a small Lake project (10 s to build).

## Asked both, and compared

| # | Question | mitos | grep | Better |
|---|---|---|---|---|
| 1 | who uses `onlyCalled` (Go) | 1, right | 1 + the definition | same |
| 2 | who uses `readMod` | 3 users, with the name of each function | 6 lines, no functions | mitos to choose a file, grep to edit |
| 3 | who uses `repository.inside` | 3 users, right | 5 lines | the same split as 2 |
| 4 | who uses `goEnv` | "2 things are named goEnv", also with `--in cli/readers/go`. Asked again: 3, right | 3 + the definition | grep, one step |
| 5 | who uses `reader.group` | 8, right, with what each passes | 22 lines | mitos |
| 6 | who uses `reader.emit` | 19 users. 9 of them without their line of code | 23 lines, all with code | grep to edit, mitos for who |
| 7 | who uses `values.of` | 11, `COMPLETE`. Its own 6 calls of itself are not said | 25 lines | **grep**: a new signature has to change all 25 |
| 8 | who uses the constant `storable` | "nothing is named storable" | 2 uses | **grep** |
| 9 | who uses the type `line`, the type `reader`, the field `reader.modules` | "nothing is named", or 8 Lean names `line` | right for the field, noise for `line` | grep |
| 10 | who uses `reachOf` (Lean) | checkout: "nothing is named", 2 files not built. Lake copy: 7, right | 7 | grep. In the copy the same |
| 11 | who uses `Source` | checkout: nothing. Copy: `COMPLETE`, nobody. **So it is dead code** | only the definition, but the word is common | mitos: it is a proof |
| 12 | who uses `wordsOf` | copy: 10, right | 13 lines, with the definition and a comment | mitos: with the function of each |
| 13 | who uses `Cli.readers` | 7, right, and none of `config.readers` | 20 lines, 9 of them another thing | **mitos** |
| 14 | who uses the field `Reader.source` | the 4 right users, but `OPEN` because of 6 files with a `#guard` and one that is not built | 11 lines, 8 of them another `source` | mitos for the list. The `OPEN` is noise |

## All at once

| What | Result |
|---|---|
| Each use of a function in `cli/readers/go`, against `go/types` | 549 pairs. mitos has all but those where a function uses itself (16 functions). Methods of an interface without a name have another name, not a gap |
| Each pair of definitions in the Lean reader, against a search for the last word of the name | search: 288 pairs, 62 only there. 60 are wrong (`Id.run` for `run`, a local `has`). 2 are right, and one of these is bug 1. mitos: 247, 21 only there, all by an inferred type (`main` needs `Read`) |

## Used without a comparison

- **The order of the Lean files.** I read the links that the reader prints (not a command of `mitos`) and added them up by target file. My first
  table had no circle, and the 17 files compiled on the first try. Grep cannot do that. This helped most.
- **Which new Go files stand alone.** The same sums: `repository`, `repair`, `overlay` and `reachable` need nothing of the other 28 files. This says what can be a package.
- `ask readMod --to reader.group`: `NO`, right and quick.
- `checks cli/readers/go/main.go`: "lake --dir cli test". Right, and too wide: I needed to know which suite. The brief and the names of the suites said it.
- Text only: `git grep Files.lean` for the build command, the links of the README and `mitos.toml`. mitos does not claim that.
- Reading the code: `sed -n`. I read all of the changed files. No question replaces it before a split.

## What it would need, so that I take it first in a refactor

1. **Lines, not only users**: each place that has to be edited, also in the function itself. A flag such as `--lines`. Today I ask mitos, and then grep all the same.
2. **Go types, constants and fields.** A split moves those too. Until then the answer should say "constants, types and fields of Go are not followed", and not "nothing is named".
3. **`mitos map <folder>`**: the links between files, or between groups that I give in a table, and the circles. The facts are there. Only the sum is missing.
4. **`--in` should settle a name that two folders have**, or `--use grpc` should not offer names of Lean first.
5. **The reader for Lean in a Lake target.** Mitos cannot read its own Lean reader today.
6. `checks` down to the suite, for a test program that takes one.
7. Fewer `OPEN` by `#guard`: a file whose commands were elaborated without errors could be asked for what they used.

Verdict: for "who uses this, and is it dead" it was right each time but for bug 1, and better than grep for common words. For
editing I used grep. For planning a split, the links are worth more than the commands that show them.
