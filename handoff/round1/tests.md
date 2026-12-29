# Slice `tests`: the safety net and the module boundaries of `cli/`

`ISSUES`. Revision `ab4599a426faf61a95c8ead25517a8cfb4500dd0`. Every number here comes from a run on it, one run each,
on a machine that other workers used too.

| File next to this one | What it is |
|---|---|
| `tests-graph.py` | The import graph: depth, who imports whom, which imports are redundant |
| `tests-inventory.lean` | Each function: lines, pure or IO, and which names each file really uses of another |
| `tests-same.lean` | **Shows that a move changed nothing**: one hash for each declaration |
| `tests-diff.py` | Old program against new one, on each question that the suites ask |
| `tests-boundary.lean` | What a pure module must not have: IO, `partial`, axioms, other code in its place |
| `tests-resolver.lean` | Prototype proof: `resolver` loses no file (3 theorems, 17 lines, no `sorry`) |
| `tests-guards.lean` | Six `#guard`s for mutants that no suite notices |
| `tests-twonames.sh` | The run for B6 |
| `tests-survivors.txt` | What `tests-diff.py` and the guards say to the nine survivors |
| `tests-mutate.py`, `tests-mutants*.log` | 24 broken decisions, and what noticed them |

## 1. Bugs

**B1. CI never compiles `Mitos/Search.lean`, so `ask_isSome` can break and nobody sees it.** No file imports it, and the
driver needs only the program `mitos` (`cli/lakefile.toml:44`). `cli/proofs` imports `Mitos.Views` alone. The README
names the theorem (`cli/README.md`, What is proved). Proof:

    echo 'theorem Mitos.broken : 1 = 2 := by decide' >> cli/Mitos/Search.lean
    lake --dir cli build --wfail mitos-cli-test mitos   # exit 0
    lake --dir cli test -- Kit                          # exit 0
    lake --dir cli build --wfail Mitos                  # error: build failed

`mitos doctor` says so itself: "No check builds 3 Lean files: ! cli/Mitos/Search.lean". So `mitos checks
cli/Mitos/Search.lean` answers `COMPLETE` and lists `lake --dir cli test` only because of `reads = ["cli/**"]`.
Repair, tried: `needs = ["mitos", "Mitos"]`. The broken file then fails the build, and `doctor` no longer lists it.
(`cli/proofs` was not built here, because CSLib was not on the machine. Its one file does not import `Mitos.Search`.)

**B2. A theorem of `Mitos/` can rest on an axiom, and CI is green.** `--wfail` stops `sorry` and nothing stops `axiom`.
Only `holes_eq_once` (`Mitos/Answer.lean:190`) and `ask_isSome` (in the file of B1) have `#print axioms`. Proof: with
`axiom trust (p : Prop) : p` in `Leads.lean` and `leads_way ... := by exact trust _`, `lake --dir cli build --wfail Mitos
Cli mitos-cli-test` ends with 0. No such axiom is there today (`grep`, and `tests-boundary.lean` on all of `Mitos/`).

**B3. The suite `Imports` reads each Lean file of the repository, and its lane looks only at `cli/`.** A pull request that
adds `eval/odd.lean` with `import`, a new line, and `Lean` skips the lane (`ci-lane.sh:240`), and then `Imports` is red on
`main` and in the next pull request of `cli/`. Proof: that file, `git add`, `lake --dir cli test -- Imports` gives
`FAIL ... got ["eval/odd.lean: Lean"]`, and the `git diff --quiet` of the lane says that it would skip. Small.

**B4. A folder below `cli/Cli/` breaks the suite `Skills`**, because `Skills.lean:53` reads that folder and not those below
it. Proof: `Show.lean` moved to `Cli/Render/Show.lean` gives "the program never says NO PULL REQUEST RUNS THESE". It fails
and does not pass by mistake, so it is only work for a split. `Skills.lean:55` also has the path of `Setup.lean`.

**B5. `cli/proofs` can never import a file of `Cli/`.** Mathlib brings the package `Cli` (lean4-cli), whose library `Cli`
claims each module `Cli.*`. In a small copy with an empty stand-in for lean4-cli of that setup, `import Cli.Found` gives "no such file ...
l4cli/Cli/Found.lean", and `import Mitos.Views` works. An extension that uses Mathlib should have the same limit (not run). So what has to be
proved with Mathlib or CSLib goes to `Mitos/`, and not to `Mitos/Core*`, `Mitos/Impl*` or `Mitos/Proofs*`, which `core/` has.

**B6. A second script with the same name takes a check out of a `COMPLETE` answer.** `Files.find` (`Scripts.lean:413-423`)
gives nothing when a name fits two scripts, and nobody says so. With `cd "$1"; bash go.sh` in `all.sh`, `mitos checks x/go.sh`
lists `./all.sh x`. After `y/go.sh` is added it says `COMPLETE ... 0 checks`, and `./all.sh x` still runs `x/go.sh`. Proof:
`bash tests-twonames.sh <mitos> cli/lean-toolchain`, output in `tests-twonames.txt`. The last line of the answer says that "a folder or
a pattern in a script is not followed", which is near to this but does not name it. Repair, not tried: a name that fits two
scripts reads both, or opens the answer. `ambiguous-script-first` below shows that no suite holds this either way.

## 2. (a) The graph

    python3 tests-graph.py cli

`Repo` < `Lake`, `Found`, `Passed` < `Reader`, `Ci`, `Imports`, `Config`, `Run` < `Extension`, `Scripts`, `Before` < `Table`,
`Wired` < `Code`, `Facts` < `Uses`, `Ask`, `Lead`, `Setup` < `Rules`, `Show` < `Main`. It is acyclic. `Repo`, `Lake` and
`Mitos.Walk`/`Ledger` are the hubs. The odd edges, by the names that are really used:

| Edge | What it takes | Repair |
|---|---|---|
| `Table` -> `Config` | one name, `Config.keys` (`Table.lean:51`). The four keys of checks are written there and in `Config.lean:105` | One list of keys in the file with the TOML helpers |
| `Table`, `Show` -> `Found` | `unique` | `unique`, `alike`, `many`, `lines` in `Cli/Text.lean` |
| `Show` -> `Wired` (through `Uses` -> `Code`) | `givenOf`, `givenText`. With them `checks` brings in the readers and extensions | Next to `Answer`: `Mitos/Views` or `Cli/Walked.lean` |
| `Uses` -> `Code` -> `Wired` | `codeOf`, `Code.use` | `Code` without `Wired.code`, which goes to `Ask` |
| `Rules` -> `Ask` | one function, `Walked.reached` | Next to `Walked` |
| `Reader` -> `Passed` | **nothing**. Four files get `treeOf` by this way | `treeOf` in the Git file. `Passed` keeps the pass file |
| `Before` -> `Reader` | `home` | In the cache file |
| `Config` -> `Lake` | five TOML helpers | `Cli/Toml.lean` (`Lake.lean:48-69`) |
| `Config` -> `Found` | `Place` | `Cli/Place.lean` |
| `Show` -> `Facts`, `Uses` | the types `Facts` and `Uses`, which stand in files with IO | Types in a pure file |

How much is pure (`tests-inventory.lean`, functions only, without types):

| | pure | IO | theorems |
|---|---|---|---|
| `Cli/` | 170 functions, 1,446 lines | 67 functions, 921 lines | **0** |
| `Main.lean` | 2, 34 lines | 9, 148 lines | 0 |
| `Mitos/` | 58, 174 lines | 3, 17 lines (`serve`) | 60, 543 lines |

So 58% of the lines of `Cli/` and `Main` are pure by type, with no theorem, and 12 functions or parts are `partial`, which no
theorem can speak about: `ofWords`, `buildOf`, `closure`, `globMatch` (2), `reach`, `callOf`, `follow`, `pieces`, `unit` (3).
**Of 1,013 lines in IO functions about 352 have an effect** (a search for `←`, `IO.`, `throw` and `sh`). The rest are decisions without a type that says so:

| Function | Lines | With an effect |
|---|---|---|
| `wired` | 73 | 11 |
| `gather` | 68 | 8 |
| `doctor` | 45 | 15 |
| `follow` | 36 | 2 |
| `usesOf` | 31 | 5 |
| `Wired.judge` | 30 | 2 (one is `walk`, one a `throw`) |
| `Wired.lead` | 18 | 1 (a `throw`) |

The same search is written by hand eight times next to the proved one: `closure`, `buildOf`, `Scripts.reach`, `follow`,
`before` in `reply` (`Show.lean:61`), `usersOf`, the `while` of `doctor` (`Setup.lean:167`), and the one in `Files.lean` of the
reader. The `Reach` prototype of the slice `readers` can take most of them.

**No gate check covers `cli/`.** `gate/MitosGate/Imports.lean` has no row for it, so its layer is `outside`, and the walk starts in
other folders. `Manifests` pins the path of `mitos-cli`, and the suite `ModuleSystem` asks for `requiresModuleSystem`.

### Layers

| Layer | Has | May import | Files (today's names, or those of the other slices) |
|---|---|---|---|
| 0 `Mitos/` | Links, answers and their proofs. No IO but `Extension.serve` | itself | also `Group`, `Line`, `Facts` of the slice `ask` |
| 1 Text | Strings and paths | nothing | `Text`, `Path` (`clean`, `join`, `below`, `globMatch`), `Place` |
| 2 Parse | Text to data | 1 | `Shell`, `Word`, `Yaml`, `Steps`, `Pieces`, `Ci`, `Calls`, `Toml`, `Config`, `Table`, `Lakefile`, `Found`, `Options` |
| 3 Decide | Data to a ledger, a plan or a verdict | 0-2 | `Build`, `Resolve`, `ChecksLedger`, `Assemble`, `Names`, `Plan`, `Touched`, `Run/Verdict`, `Exit` |
| 4 Render | Data to text and JSON | 0-3 | `Show`, `Ask`, `Lead`, `Rules`, `Draft` |
| 5 `Cli/Io/` | Git, disk, processes. Each function reads or writes, and decides nothing | 1-3 | `Git`, `Cache`, `Read`, `Extension`, `Gather`, `Headers`, `Disk`, `Worker`, `Before` |
| 6 Commands | One for each command, and `Main` | all | `ChecksCommand`, `AskCommand`, `RunCommand`, `Setup`, `Doctor` |

Put the **IO** in the subfolder and leave the pure files flat: there are fewer of them, the rule is one sentence ("only `Cli/Io/`
and the commands do IO"), and the captions that `Skills` looks for stay where they are. `include_str ".." / "readers"` needs one
`..` more in a subfolder, so the table of readers stays flat.

**Do not split** `Answer.lean` (the search and its check are read together), `Kit.lean` (194 lines, one job), `Lts.lean`, or a suite
with its test data in it (`GoBroken`, `Values`, `Lean`).

## 3. (b) What the suites see

Direct tests of pure functions: 89 `#guard`s in the files, and the suites `Config`, `Reader`, `GoBroken` (`Found.parse`), `Projects`
(`parseToml`). They are quick. **No direct test at all**: `Lake`, `Imports`, `Facts`, `Table`, `Setup`, `Ask`, `Lead`, `Rules`, `Passed`,
`Before`, `Extension` and `Main`. All other suites run the program: the 399 checks of `Checks`, `Run`, `Scripts`, `Uses` and `First` take 111 s, and one
question of a pure function takes a Git repository and `lake build`. That is why so few cases of `Lake.lean` exist.

24 decisions broken, one at a time: **15 were noticed and 9 survive.**

| Survives | Where | Seen by |
|---|---|---|
| `lean-toolchain` is not read by a check | `Facts.lean:87` | `tests-diff` on this repository, 3 of 31 answers |
| No lakefile is read by a check | `Facts.lean:87` | the same, 5 of 31 |
| A target that nothing defines is not said | `Facts.lean:115` | a small project: that line goes from the answer |
| `needs` of a target is not followed | `Lake.lean:164` | `tests-diff`, 1 of 31, and a `#guard` |
| `A.*` without the module `A` | `Lake.lean:129` | a `#guard` only |
| An import that two files fit counts for one | `Imports.lean:63` | a `#guard`, and `tests-resolver.lean` |
| `package/target` is dropped | `Lake.lean:175` | a `#guard` only |
| Two scripts fit a name: take the first | `Scripts.lean:421` | a small project: `./all.sh` is then listed |
| `eval "$COMMAND"` counts as read | `Scripts.lean:453` | a small project: `OPEN` becomes `COMPLETE` |

Each ran against `Scripts`, `Uses`, `Run`, `Checks`, `First` and `TypeScript`, which are all the suites that call `checks`, `run` or
`doctor`. The last column shows that each one does change an answer, so none is only another way to write the same.

| Noticed | By |
|---|---|
| `import-only-near`; `cover-ignores-roots`; `draft-is-complete` | `Checks`; `Uses`; `Scripts` |
| `stuck-ignored-in-exit`, `pass-of-any-tree`, `pass-while-files-change`, `changed-not-following-new` | `Run` |
| `reader-key-without-env`, `rule-star-start`, `lead-star`, `foreign-vouches-too-much` | `Lean` |
| `slip-silent`, `lost-name-silent`; `lost-call-silent`; `new-code-ignored` | `Names`; `Acme`; `Cheats` |

For `mitos ask` the net held: all 7 were noticed. For what a check builds and reads it is thin: all 9 survivors are in `Facts`, `Lake`,
`Imports` and `Scripts`. `mitos checks examples/acme/lean-toolchain` says `COMPLETE` with 9 checks, and with the first one `COMPLETE`
with 5. I chose the 24 by hand, so 9 of 24 is no rate for the whole program.

`needs-not-followed` first failed the build, for a variable that the change left unused. With `warningAsError` off it survives.

`tests-guards.lean` has six `#guard`s on `globFiles`, `buildOf` and `resolver`, which are pure today. They take 0.5 s and fail for
`needs-not-followed`, `glob-star-without-root`, `import-one-file-of-many`, `package-prefix-dropped`, and for an unknown name that `buildOf` drops. They can go
into `Lake.lean` and `Imports.lean` before anything moves.

## 4. (c) What shows that a move changed nothing

**Two tools, for two kinds of pull request.**

**1. A move** (`tests-same.lean`): one line for each declaration, with a hash of its type and its value. What is private has its file
in its name, so that is left out. A helper that Lean shares inside of a file (`match_1`) counts as its text. An `implemented_by`,
`extern` or `csimp` is in the line too.

    lake --dir cli build Mitos mitos && lake --dir cli env lean tests-same.lean | sort > before.txt     # 2 to 7 s
    # move, build again, the same into after.txt
    diff before.txt after.txt     # nothing

| Tried | Differ, of 2,184 |
|---|---|
| `Scripts.lean` into 9 files (`scripts-split.py`) | 0 |
| `Show.lean` into 4 (`checks-split-show.patch`) | 0 |
| `yaml` into a file of its own; `Show.lean` into a folder | 0 |
| `lean-toolchain` left out of one list in `gather` | 1, `Cli.gather` |
| A new field in `Table` | 38 lines of `diff` |
| A decision inside of a `partial` function (`buildOf`; the row is `buildOf.go._unsafe_rec`) | 1 |

This is stronger than any set of golden outputs, since it holds for each input. It says nothing about a function whose text was
changed. A file with `#guard`s needs a `meta import` for each file that they use, also through others: the build says so.

**2. A new shape** (`partial` to total, IO to pure). First choice: keep the old function in the pull request and prove `new = old`,
or run both on the same data, as `checks-Diff.lean` does. Then `tests-diff.py`: it puts a stand-in for `mitos` under the test
driver that runs the old and the new program for each `ask`, `checks`, `rules` and `doctor` of a suite and compares **all** of the
text and the exit code. So each project that a suite makes is a case, also what the suite does not look at.

    python3 tests-diff.py <old mitos> cli Written Config Kit          # 23 questions in 5 s, and 22 on this repository in 42 s
    python3 tests-diff.py <old mitos> cli Scripts Uses Names Holes First   # 54 in 117 s

The split of `Scripts.lean` into 9 files, with all 20 suites that have a question for it, one job: **689 same, 0 differ in 513 s**, and 31
same on this repository in 39 s (`tests-diff-split.txt`). Give it the suites of the files that moved, and it is one or two minutes.


Of the nine survivors it finds 3 on this repository. It finds a difference only where a question meets it, so it misses the other 6. It does not compare `run` and
`setup`, which change the folder, and `Get`, `Imports`, `Kit` and `Projects` have no use for it. Do not keep golden files in the
repository: each change of the wording (#1808) would change them, and the old program is one `git worktree` away.

Both are for the author of a refactor and not for CI. The pull request says "2,184 declarations, 0 differ".

## 5. (d) Is it the proved function that runs?

| Danger | Today |
|---|---|
| An answer that did not pass the check | **Types**. `Answer` has the proof in it (`ok`), and `Walked.answer` is one. `Cli/` cannot make one up |
| `complete` said by hand | Open. `Reply.complete` is a plain `Bool` (`Show.lean:89`), and so is each exit code in `Main` |
| `sorry` | `warningAsError` and `--wfail` |
| An axiom | Open (B2) |
| `implemented_by`, `extern`, `unsafe` in `Mitos/` or `Cli/` | No check. None is used. One `csimp`, with its proof. With `implemented_by` on `Found.links` the build passes, and only a test failed |
| `partial` | No check. 12 in `Cli/`, none in `Mitos/` |
| An extension that runs something else | `readers/proof/Check.lean`, tested by `Swaps` and `Cheats`. It trusts each module `Mitos.*`, so what goes there is trusted by it |

`tests-boundary.lean` asks Lean's environment for all of this in 1.5 s. With an axiom, a theorem on it, an `implemented_by` and an IO
function planted, it named each of the four, and the build with `--wfail` was green. The cheapest form is a suite that runs it as
`Extension.lean` runs `Check.lean`, with the rule "not in `Cli/Io/` and no command".

**It is not needed at the start.** The rule of this repository is to add a check after its problem has happened. B1 has, and is one
word in the lakefile. IO in a pure file and an axiom have not. Until then the types do most of it: a pure function
that has `Except` and not `IO` in its type cannot run anything, and its theorem stops compiling when someone changes that.

## 6. The prototype proof

`resolver` (`Imports.lean:54-63`) says which files an import can mean. If it loses one, a check is left out of a `COMPLETE` answer.

```lean
theorem resolver_near (hs : src ∈ nearSources ps file) (hf : has.contains (moduleFile src mod) = true) :
    moduleFile src mod ∈ resolver ps has file mod
theorem resolver_none (h : resolver ps has file mod = []) : ∀ src ∈ sources ps, has.contains (moduleFile src mod) = false
theorem resolver_there (h : f ∈ resolver ps has file mod) : has.contains f = true
```

It compiles on the real definition without a change, 17 lines, with Lean's three axioms. With the mutant `fs.take 1`, which all
suites let through, it does not compile. Nothing stood in the way: the function is total and has no `Id.run`.

What is worth a theorem next, in this order: `buildOf` and `closure` (slice `checks` has them), `Plan` loses no need (same slice), then
that `gather` opens an answer for each `unknown`, `missing` and `bad`, once its second half is a function. **A `#guard` is the
better tool** for lists of names such as the files that a build reads (`Facts.lean:87`): a theorem would say the list again.

## 7. Order

| # | What | How to show it | Conflicts |
|---|---|---|---|
| 1 | `needs = ["mitos", "Mitos"]` (B1) | break `Search.lean` once, see it fail | none |
| 2 | The six `#guard`s, and cases for the other survivors: a changed `lean-toolchain` and lakefile, a wrong target, `eval` | they fail for the mutants | none |
| 2b | B6, with its case | changes behaviour | none |
| 3 | `Text`, `Path`, `Toml`, `Place`, `treeOf` to Git, `givenOf`. This cuts all odd edges but two | `tests-same`: 0 | low. #1808 uses `alike` and `many` and does not move them |
| 4 | The moves of the other slices, one file a pull request (`Scripts` first: nobody else changes it) | `tests-same`: 0 | `Ask` and `Lead` after #1808 |
| 5 | `Cli/Io/`, with `Skills.lean:53-55` to read below folders | `tests-same`: 0 | none |
| 6 | New shapes: `gather`, `wired`, `judge`, `lead`, exit codes | `new = old` or both side by side, then `tests-diff.py` | #1753 with `wired` |

With 3 to 5 before 6, a reviewer never has to read a moved line for a change. A behaviour change (#1797, #1804, #1749) merges in between
at no cost, because `before.txt` is made anew from `main`.
