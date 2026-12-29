# Slice `readers`: the readers for Lean and TypeScript, the proof check, and the format

**ISSUES.** Revision `ab4599a426faf61a95c8ead25517a8cfb4500dd0`. Lean 4.37.1; also tried with 4.29.0 and 4.24.0.

## 1. Answers to the questions

**Can a pure part be compiled by both `cli` and the embedded reader? Yes, tried.**
- `readers-Reach.lean` is a `module` file with definitions only. The reader's `Files.lean`, which is no `module`, imports it.
  The reader built this way with Lean 4.37.1 and 4.29.0. With 4.37.1 its output for this repository is the same, byte for byte (14,369 lines).
- Under Lake it works as a `lean_lib` of `cli` with `srcDir = "readers/lean"`, next to a library with the proofs (`lake build --wfail`, 9 jobs, green).
- **Definitions and proofs have to be in two files.** The proofs gave 3 errors with Lean 4.29.0, the definitions none. Only the definitions are embedded.
- Lean 4.24.0 cannot build the file (`module` is experimental there). It cannot build today's reader either (`String.dropEnd`,
  `String.ofList`, `String.copy` are missing), so nothing is lost. The README names no oldest version.
- It must be a `module`, because `cli/lakefile.toml:4` has `requiresModuleSystem = true`.

**What stops a proof today:** the reader is in no Lake target of `cli`, `Id.run do` with `while` in 8 functions (`while` has no equation to use), and
IO between the decisions (`saysNeeds`, `neededBy`). The `unsafe` reads are no obstacle: they are two leaves (`Files.lean:59-75`).

**How often is the format written?** Four writers and one parser, and no two share a definition:

| Where | How |
|---|---|
| Go `line`, `readers/go/main.go:45` | one struct for all kinds, each field optional |
| TS `readers/ts/lines.ts:1-31` | one type for each kind. The best of the four |
| Lean `say`, `readers/lean/Main.lean:42` | a list of pairs, so a wrong key compiles |
| `Part.lines`, `Mitos/Extension.lean:104` | a list of pairs |
| parser `Found.parse`, `Cli/Found.lean:115-178` | one loop with 10 mutable variables |

`textHash` is there twice as well (`Files.lean:54`, `Cli/Found.lean:25`). If they differ, no code is shown.

**One definition with a round trip: yes, tried** (section 3). It stops at the JSON object. `Json.compress` and Lean's JSON parser are
`partial` (`Lean/Data/Json/Printer.lean:167`, `Parser.lean:75-244`), so text to text cannot be proved. The Go and TS writers stay tested.

**Is the TS split a model for Go?** Mostly yes. The imports have no circle: `lines, names -> out, projects -> program -> imports, values, rpc -> code,
implementations -> main`. Take from it: the types of the lines alone in a file, `Out` as the only one that prints, and holes that say *what* is unknown
(`Unknown`, `lines.ts:34-47`) and are turned into groups at the end. **Do not copy `out.ts`**: it is a store of facts that others fill
(9 public sets), a printer, and the decision how wide a hole is (`close`, `folders`: 115 lines). Both TS bugs below are there.

## 2. Responsibilities

| File | Lines | What is in it |
|---|---|---|
| `Files.lean` | 13-94 | the build of a file: trace, hash, `.olean`, `.ilean`. IO and `unsafe` |
| | 96-107 | which written name a made one belongs to |
| | 109-123 | header of a source and paths (`inRepo` is pure) |
| | 125-177 | `bare`, a lexer. Pure |
| | 179-243 | which package needs which. `saysNeeds` reads files and decides in one function. The closure in `neededBy` is pure |
| | 245-284 | which module file wins, and what a file reaches. Pure |
| | 286-337 | words, commands, quotes. Pure |
| | 339-370 | `registered` and shared parts. Pure but for the type `Read` |
| | 372-490 | the `Project`, how it is loaded, how old a build is, the order |
| `Main.lean` | 19-54, 76-93 | forgotten commands, shown names, `say`, groups |
| | 56-74, 102-165 | names of a file; usages |
| | 167-241 | `simp` by `rfl`; links |
| | 243-296 | copies made by an attribute |
| | 298-326 | holes of a file that is not built or has an `example`, and `main` |
| `Check.lean` | 61 | one thing. Leave it |
| `Cli/Reader.lean` | 18-72 / 74-162 | the table of readers / building, keeping and running them. Two things |
| TS `code.ts` | 345 | names, computed members, calls, asked calls. One walk: keep it together, or move `asked`+`argument` (25 lines) |
| TS `out.ts` | 214 | see above. Split |
| TS `main.ts` | 145 | reading as text (49-80) is a thing of its own |

The other 9 TS files have one job each and at most 211 lines.

## 3. What can be proved

By the harm that a mistake does. All of these can give a false `COMPLETE`.

| Decision | Statement | Tool |
|---|---|---|
| 1. The lines | `Line.ofJson l.toJson = .ok l`, and `(Part.lines p).map Line.ofJson = p.toLines.map .ok` | **Proved** |
| 2. `reachOf`: who can import a name (so what a hole covers) | `b in reach ... start <-> Leads imports start b` | **Proved** |
| 3. `Found.parse` loses nothing | with a step `add : Found -> Line -> Except _ Found`: each `.hole` line is a hole of the result, each `.link` a link | Provable after 1. Not tried |
| 4. `importsOf`: which module file wins | `isModule m (files i) -> (files i).package = p -> i in candidates p m`, and for another package only if no file of `p` is known as `m` | **False today** (bug L1). Provable after the module is a list of parts and not a text |
| 5. `neededBy`, `oldOf` | the same closure as 2, with other `next`. Three loops become one definition | Follows from 2 |
| 6. `inRepo` | no part of the result is ``, `.` or `..`; `none` exactly if a prefix goes above the root | Easy, small value |
| 7. `bare`, `wordsOf` | a theorem would be about our own idea of Lean's lexer | **A differential check is better** |
| 8. `registeredIn`, `quietly`, `forgets`, `sayCopies` | "Lean can use it without its name" has no definition to prove against | Measured cases, as #1725 did |

**Prototypes** (no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`):

| File | Lines | |
|---|---|---|
| `readers-Line.lean` | 149: 105 definitions, 44 proof | Each kind of line but a call. 7 s |
| `readers-LineUse.lean` | 28 | `Part.read_back`, about the real `Part.lines` as it is today. So what is read back from a proved extension is what `Proved.part_true` speaks of |
| `readers-LineCompare.lean` | 52 | `Found.parse` rebuilt on `Line`, compared on real output: Lean (8,328 links, 3,897 holes), Go, TS. The same each time |
| `readers-Reach.lean` + `-ReachProofs.lean` | 33 + 132 | `mem_reach`, `mem_reach_files`. The one assumption: each import is a number of a file |
| `readers-BareCheck.lean` | 50 | Lean's own index says where each name is written. Is it left in `bare`? |

Two things had to change for `reach`: `for ... break` became a function with fuel, and a step became a `foldl` of `mark`.
For `Line` a proof needs `import all Lean.Data.Json.Basic`, since Lean does not show the bodies of `mkObj` and `getObjVal?`.

**The differential check on Lean's own sources** (2,490 files, 829,702 names, 4 s): 58 names are not left in their file. All are in doc comments
that Lean reads as code (`doc.verso`), but for two in `Leanc.lean`, whose index was made from another text. Lines with a backquote (43,411 names) were not looked at.
So `bare` is good on real code. It fails on L3 and L4, which that code does not have. The check belongs in the suite.

## 4. Bugs, each by a run

`sh readers-probes.sh <checkout with cli built> <empty folder>` makes each one (71 s). For the Lean probes with a use in it I also ran `lean` on the file: it compiles.

| | What | Result | Where |
|---|---|---|---|
| L1 | Two files that are not built, `import cases.«01-mid»` between them | **False COMPLETE** | `importsOf` looks up `toString m`, which has `«»`, among paths, which have none (`Files.lean:254,261,264`). The group of the hole is `"in": []` |
| L2 | `open K in attribute [instance] two`, or an `attribute` or `macro` that is indented in a `namespace` | **False COMPLETE** | `Files.lean:359-363` skips a block by its first word. The README promises a name with an attribute |
| L3 | `s!"{s.replace "/-" ""}"` in a file that is not built: the rest of the file counts as a comment | **False COMPLETE** | `bare`, `Files.lean:127` |
| L4 | `a'\b'` without spaces is taken for the character `'\b'` | **False COMPLETE**, rare | `Files.lean:168` |
| L5 | A file that Git ignores between two files that are not built | **False COMPLETE**. A limit that no page names | `Files.lean:264-270`: an import that no file fits is dropped |
| L6 | A tracked file was deleted and not yet committed | False OPEN for each `--back` | `Files.lean:425` lists it. `Cli/Repo.lean` `files` and the TS reader leave it out |
| L7 | `Lone.lean` is not built, `sub/Lone.lean` is | "2 things are named lone" | `compiled` takes a trace whose path ends with `/Lone.lean` (`Files.lean:49`) |
| T1 | `x["get put"]()` and later a key of type `"get" \| "put"` | **False COMPLETE** | `out.ts:116`: groups are found by `words.join(" ")` |
| T2 | `x["get or put"]()` and such a key | The TS reader fails, so everything is open | `out.ts:119`: two groups get one label |
| P1 | An extension requires a fork of Mitos in a folder beside it. The fork prints no holes | **"acme (proved)", false COMPLETE** | `Check.lean:19`: each module named `Mitos.*` outside of the extension's own folder is trusted |

Tried fixes, in a copy: L1 with `m.toString (escape := false)` gives Far.lean its group. L2 by reading the words of a block that has ` in` or a second line
gives `registered` in all of the probes, and 1,057 registered names in place of 1,000 on this repository. So it costs answers: measure it with #1749.
P1: compare the modules of Mitos with those that this `mitos` was made from.

**Suspicion, not shown:** `trusted` tests `startsWith sysroot` without a `/` at the end. Names in `doc.verso` comments of a file that is not built are lost.
The Go reader's `group` (`main.go:623`) prints under a name that its caller chooses, so T2 is worth a look there.

## 5. Target files

Sizes are estimates. `P` = pure and compiled by both.

| File | Its one job | Lines |
|---|---|---|
| `cli/Mitos/Line.lean` P | the type of a line, `toJson`, `ofJson`. Imports `Ledger` | 105 |
| `cli/Mitos/LineRead.lean` | the round trip, `Part.read_back` | 70 |
| `cli/Cli/Found.lean` | `Found`, groups, `add`, `parse` as a fold of `add` | 150 |
| `readers/lean/LeanReader/Reach.lean` P | one closure for reach, needs and age | 35 |
| `readers/lean/LeanReader/Modules.lean` P | packages, paths, which file is a module | 90 |
| `readers/lean/LeanReader/Text.lean` P | `bare`, commands, words, `quietly`, `forgets`, `checksOnly` | 150 |
| `cli/LeanProofs/{Reach,Modules}.lean` | the theorems. Not embedded | 130 + 80 |
| `readers/lean/Built.lean` | trace, hash, compiled files, `unsafe` | 95 |
| `readers/lean/Packages.lean` | read the lakefiles and manifests | 80 |
| `readers/lean/Project.lean` | load all, owners, registered names, age, order | 190 |
| `readers/lean/Names.lean` | how a name is shown, groups, names of a file | 110 |
| `readers/lean/Links.lean` | usages, links, `simp` by `rfl` | 130 |
| `readers/lean/Copies.lean` | copies by an attribute | 65 |
| `readers/lean/Main.lean` | holes of whole files, and the order of the steps | 45 |
| `Cli/Readers.lean` / `Cli/Reader.lean` | the table / build, keep, run | 75 / 90 |
| TS `out.ts` / `groups.ts` / `text.ts` | facts and lines / how wide a hole is / files read as text | 95 / 125 / 45 |

- **No circle:** `Reach, Modules, Text -> Built, Packages -> Project -> Names -> Links, Copies -> Main`.
- **Do not split** `bare` (one loop), `sayCopies` (one rule), `Check.lean`, `values.ts`, `code.ts`'s walk, `names.ts`.
- **Public:** nothing `private` has to change. `load`, `main` and `run` need a namespace, since the shared files bring one.
- **Three places to change with a split:** `source` in `Cli/Reader.lean:37,46,53` lists each file by hand, `built` writes `own / f` and needs `createDirAll` for a folder
  (`:110`), and the build command names each file (`:49`). A loop over the list in order is enough. Add a test that the list has each file of the folder.

## 6. Order

| PR | Moves | How to show that nothing changed | Conflict |
|---|---|---|---|
| 1 | `Mitos/Line.lean` with the proofs; `Found.parse` as a fold | Suite `Reader`, and `readers-LineCompare.lean` on the three outputs | Low. #1804 can add a field |
| 2 | Split the Lean reader into files, with the table in `Cli/Readers.lean` | The output for this repository is the same, byte for byte; suites `Lean`, `Contract` | #1749 changes `registeredIn`: land before it, or after |
| 3 | `Reach`, `Modules`, `Text` as shared files, `reach` proved | As 2, and one build with an older Lean | As 2 |
| 4 | The Lean reader and `Part.lines` write with `Line` | As 2, after sorting the keys | Low |
| 5 | TS `groups.ts`, `text.ts` | The output of `examples/shop` and the samples | #1804 can touch `out.ts` |
| Apart | Fixes L1-L7, T1, T2, P1. Each with its case, in its own PR | They change answers | L2 belongs with #1749. P1 needs a case in `Cheats` |

L1, T1 and L2 are the ones that real code meets first. They need no refactor, so they can go first.

**Not done:** no suite was run, since nothing in the tree changed. Statements 3, 4 and 6 have no prototype. Versions between 4.24 and 4.29 were not tried.
