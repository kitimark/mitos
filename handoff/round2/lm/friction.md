# Friction with mitos, slice lm, a93d300d (M = cli/.lake/build/bin/mitos)

## 1. BUG: `checks` says COMPLETE for a file that no check compiles
`M checks cli/Mitos/Search.lean` prints, with exit 0:
```
COMPLETE, given Lean, Lake, mitos.toml, scripts.
1 changed file, 0 files import them, 1 check.
These only read a changed file:
[to run] lake --dir cli test
```
`M doctor` knows better: `No check builds 1 Lean files: ! cli/Mitos/Search.lean`. Proof that it matters: with
`theorem Mitos.wrong_on_purpose : 1 = 2 := by decide` added to the file, the build of CI, `lake --dir cli build --wfail mitos-cli-test`, exits 0, and
`lake --dir cli build Mitos` exits 1. (I did not run `lake --dir cli test` or the build of cli/proofs on it.)
Likely cause, not traced in the code: `reads = ["cli/**"]` in mitos.toml keeps it out of `NO CHECK BUILDS OR READS`, so step 7 of the skill never
applies. `checks` should say `NO CHECK COMPILES cli/Mitos/Search.lean` for a Lean file that is only read. The repository has the gap itself: CI
should also build `Mitos`.

## 2. MISSING (largest noise): `uses` is OPEN for files that cannot import the declaration
`M uses Cli.join` is OPEN (exit 3) for 63 files of core/ and others, with lines of text that have the word `join`.
Proof: `M checks cli/Cli/Repo.lean --json` says `complete: true` and lists 55 files that import Repo.lean. Of the 63 files, 0 are among them.
A file that does not import the module cannot use the name, and mitos already follows the imports. It looks the same for
`uses Cli.lines` (173 files), `uses Cli.below --in cli` (cli/readers/lean) and `ask Cli.globMatch --back`; I compared only join and changed.
`uses Cli.changed --in cli`: 23 files open it, and 11 of them do not import Repo.lean, such as cli/Mitos/Answer.lean.

## 3. MISSING: "has an example or a command, and it can use this without a name" gives no line
`M uses Mitos.Query.skip --in cli`: 10 files, no line number, also not in `--json` (`open_because` is only text). The skill says "Read those", which
means all of 10 files. In the ends of the cli/Mitos files that I read, the commands were `#print axioms` and one `#guard` that is not about it.
Give the lines, and leave out `#print axioms X`: what it uses is in its text.

## 4. MISSING: nothing says what kind of declaration a name is
In `--json`, `kind` is `declaration` for a type, a function, a theorem and a constant. L4 (functions, not types) and L12 (which theorems) had to be
sorted by hand. `M ask Cli.wired --direct`: 16 of 37 are types.

## 5. WORDING: a long direct answer repeats names
`M ask Cli.wired --direct` says `uses 37 directly`, then gives 10 rows as `name (and 79, 95)` and the rest as `name:line` with repeats: `Cli.Wired` 6 times,
`Cli.Wants` 5 times, `Mitos.Wire` 5 times. That is 10 + 42 entries for 37 things. The short form should group as the long one does.

## 6. MISSING: names of a library, and text
`M uses IO.FS.writeFile --in cli` prints `mitos: nothing is named IO.FS.writeFile` and then five files such as
`? eval/cheats/core_build_write/Models/ToyRequire.lean is not built`. That reads as if a build would help. It should say that names of Lean itself are
not followed, or follow them as leaves. "Who writes files" (L9) has no direct answer. What saved L9 is that `uses Cli.sh --all` shows the source line of each user.

## 7. MISSING: `checks` hides the commands of CI that `also` stands for
`M checks cli/Cli/Lake.lean` names only `lake --dir cli test`. CI also runs `lake --dir cli build --wfail mitos-cli-test` and, for a release,
`lake --dir cli build --wfail mitos`. I saw them only after I took the `also` row out of mitos.toml for one run (put back). One line, `stands also for: ...`, is enough.
(I tried to show that a build without `--wfail` passes where CI fails, with a `sorry` in Main.lean. Both builds refused it, so I have no such case.)

## 8. BUG (small): the quoted command lacks its flag
With the `also` row gone: ".github/scripts/ci-lane.sh:226 runs `lake --dir cli build mitos-cli-test`, which mitos.toml does not list". Line 226 is
`lake --dir cli build --wfail mitos-cli-test`. The same for `.github/workflows/cli-target.yml:28`. Who copies it into mitos.toml gets a weaker check.

## 9. BUG (small): `checks --all` still cuts the list
The usage gives `mitos checks [<file>...] [--base <branch>] [--json] [--all]`. `M checks cli/Cli/Lake.lean --all` still prints
`look first at cli/Cli/Config.lean, cli/Cli/Extension.lean, cli/Cli/Imports.lean and 14 more`. "Which files compile it in" is only in `--json`
(`checks[].compiles`), which neither the usage nor the two skills say.

## 10. BUG (small): a word in a string opens the answer
`M uses Cli.sh --in cli` is OPEN: `cli/Cli/Scripts.lean has the word sh in an example or a command, and Lean does not say what it is`. Its line is
`#guard pathsIn "bash \"$here/a.sh\" ./b/c.py ${x}/../d.sh e." == ...`. The word is only in string literals.

## 11. MISSING: an unnamed instance cannot be asked by its place or type
`M uses 'cli/Mitos/Walk.lean:48'` and `M uses 'Decidable (Takes q s t l)'` both say `nothing is named`. I had to guess `instDecidableTakes`.
`M uses Takes` does list it, so a user can find it in two steps. A `file:line` as the start would do.

## 12. WORDING
- `lean` is the name of a row that is a command: `128 lean   variable {G : Graph} ...`, `45 lean   #guard alike ...`. In `ask --back` the same thing is called
  by its file, `cli/Cli/Repo.lean  cli/Cli/Repo.lean:80`, and it is counted among the `18 declarations`. Say `#guard` or `a command`.
- `ask Cli.globMatch --back --all` prints 74 lines `is not built` before the answer. The answer should come first.
- `--in cli` narrows the reasons of `uses`, but not those of `ask --back`, which still lists gate/ and eval/. That is right for a long way, but it is not said.
- `checks` with files under `NO CHECK BUILDS OR READS` is COMPLETE with exit 0 (here 106 files, for the whole branch). The usage says that `run` exits 3 there.

## What was good
The first question took 3.5 s, later timed ones 0.2 to 0.8 s. `uses` with the source line was the answer for L1, L2 and L8 without opening a file. `ask --to`
answered L5 at once, also the two NO. `uses` found users through `simp` and `decide` that have no text (Answer.mark, parent_mem, search_passes for L7).
