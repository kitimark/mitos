# Slice `scripts`: Scripts, Shell, Ci, Run, Passed, Before, Repo, and the run part of Main

ISSUES. SHA `ab4599a426faf61a95c8ead25517a8cfb4500dd0`. All line numbers are at this SHA, in `cli/`.

Files next to this one:

| File | What it is |
|---|---|
| `scripts-verdict.lean` | Prototype: PASSED is true. No `sorry`, 247 lines (about 105 of definitions, 120 of proof) |
| `scripts-lexer.lean` | Prototype: a lexer that cannot lose text. No `sorry`, 160 lines (13 of proof) |
| `scripts-split.py` | Splits `Scripts.lean` into 9 files. It was run: it builds with `--wfail`, answers are the same |
| `scripts-bugs.sh`, `.txt` | A run for each bug, and its output |
| `scripts-racy.sh` | The worst bug alone, also with the repair |
| `scripts-yaml-oracle.py`, `scripts-yaml.lean` | The YAML reader against PyYAML |

## 1. Responsibilities

`Cli/Scripts.lean` (533 lines) has eight:

| Lines | Responsibility |
|---|---|
| 22-72 | What a script file is, the paths on a line, lines without comments |
| 74-135 | A YAML reader |
| 137-170, 519 | Steps of a workflow: `runsOf`, `working-directory` |
| 172-253 | **A second shell lexer** (`unit`, `pieces`), one line at a time, with `cd` |
| 255-365 | Calls of Lake: options, whole text to run again |
| 367-400 | What CI runs of Lake, and `leanprover/lean-action`. Reads files |
| 402-423 | Which tracked file a path means |
| 425-531 | Following scripts from file to file. Reads files |

**There are three readers of the shell**: `Shell.shell` (`Shell.lean:57`), `Scripts.pieces` (`Scripts.lean:206`) and `Ci.commandsOf`
(`Ci.lean:57`, splits at spaces). They do not agree on what can stand before a command: `Shell.keywords` (`Shell.lean:36`) has no
`timeout`, `Scripts.before` (`Scripts.lean:266`) has it. Bug 6b comes from that. One lexer with three users is the real repair, and it
changes behaviour, so it comes after the split.

`Cli/Run.lean` (272): the result of one check (29-52), the folder of a run on disk (54-88), the worker (92-111), processes (113-146),
errors of a log (148-207), and watching with the verdict (209-269). IO and decision are mixed in:

- `work.steps` (99-108): "run the next, stop, or nothing" and "is it a pass".
- `Job.watch` (233-245): when it is over, and the verdict.
- `runChecks` (256-257): which commands are left to run.
- `keepPass` / `passed` (`Passed.lean:29-43`): the format of the file, in both directions.
- `Main.run` (`Main.lean:191-204`): the exit code from the verdict and the answer.

`Repo.lean` (119) has four small ones: `sh`, Git, paths and patterns, words for people. `Main.lean` has two parsers of options
(`checks.go` 62-88 and `options` 99-120). They answer the same mistake in two ways: `checks --base` says "unknown option --base",
`run --base` says "--base needs a value".

## 2. Provability, by how bad a wrong answer is

**1. PASSED (`Run.watch`, `Run.work`, `Passed`). Prove it. Done as a prototype.**

```lean
theorem passed_true {w : World} (h : Reachable w) (hf : w.folders n = some f)
    (hv : f.verdict tree asked = .passed) : ∀ c ∈ asked, ⟨tree, c, 0, tree⟩ ∈ w.history
theorem passed_said (hn : f.ends.length = f.todo.length) (h : ∀ e ∈ f.ends, e.good) : f.verdict f.tree f.asked = .passed
theorem read_add (h : q ∈ readPasses (addPass text p)) : q = p ∨ q ∈ readPasses text
```

`World` is the text of `mitos-passed`, the folders of runs, and a history of what really ran (files before, command, exit code, files
after). `Reachable` allows each order of: a call, a worker's step, a worker that is killed, a stop, a deleted folder. So the theorem is
about what happened and not about the notes. It does not restate `verdict`: it needs that a pass from an older run, or one that
was left out of `todo`, is true too.

*What stood in the way:* everything is inside `IO` loops with `let mut`, and the pass file is read with the old `String.splitOn`,
which has no theorems. `String.split` with a character has one in core (`String.toList_split_intercalate`), so Mathlib is not needed.

*What the theorem found:*
- `read_add` is **false** for the format of today (bug 2). A `#guard` in the prototype shows it.
- The name of a folder is a 64-bit `hash` (`Run.lean:251`), and nobody compares what is in it with the question. The prototype
  writes `asked` down too and `verdict` compares. One more line in `job`.
- What is left to trust has one name: `treeOf`. That is where the worst bug is (bug 1).

*What it does not say:* a file that changed and changed back during one command, files that Git ignores, and the lock. A worker's
step is one step in the model, which is right as long as the lock holds.

**2. A command that nobody can read opens the answer (`Shell`, `hidden`). Prove one part, test the rest.**

`shell` is one `Id.run do` with five moving variables and inner loops that run to the end of the file. If `"`, `${`, `$((`, `'` or a
here-document has no end *for this lexer*, all that follows becomes one word, and nothing is said (bugs 6c-6e).

"No character is lost" is worth proving only in a shape that keeps it true when a rule is added. In the prototype `rule` says how
many characters the next sign has and what is open after it, and `lex` cuts the text. Then

```lean
theorem lex_raw (s begun cs) : (lex s begun cs).1.flatMap (·.raw) = cs
theorem lex_lines (s begun cs) : ((lex s begun cs).1.map (·.raw.count '\n')).sum = cs.count '\n'
```

hold for each set of rules (13 lines). Termination is free, since a rule cannot take zero characters. What has no end, or fits no
rule, is a sign `lost`, and that becomes a hole. `"${a:-$(b)}"`, backticks and arithmetic need no code of their own: the stack knows.
The theorem alone does not repair bug 6. The kind `lost` and the stack do.

*It is not noisy:* on the 60 shell files of this repository nothing is `lost`. On 277 valid scripts of the system 7 are, 6 of them
because the prototype does not know `<<-` with tabs, 1 for `case` inside `$( )`. All 337 texts come back whole. 5.5 s for the 277, interpreted.

The next statement, once `parse : List Token → List ShellCommand × List Token` exists (second part: not understood): each token is
in a command, is blank, a separator or a comment, or is in the second part. Not prototyped. **Not** worth a theorem: that the
commands are what Bash runs. That needs a model of Bash. Use `bash -n` and a corpus, as above.

**3. Following scripts (`follow`, `Scripts.reach`).** If one is left out, a check is left out. Statement: each file that a chain of
`names` leads to is in `reach`. In the way: `partial`, `HashMap`, reading inside of the loop. `Mitos/Search.lean` proves this search
already. So the cheap way is to give `names` to the core as links and ask, and to keep only the reading here. A proof of
its own would be a copy. Do this last.

**4. YAML (`yaml`, `runsOf`).** A differential test is better, see below. The one change that it needs: say when a line was not understood.

**5. `Ended.parse`, `clean`, `globMatch`, `firstErrors`, the options, the exit code of `Main.run`.** Tests. A theorem about the exit code would only
restate the `match`. `globMatch` decides `skip` and `reads`, and its `#guard`s are few, but no run showed it wrong.

### The YAML question

| Way | Cost | Verdict |
|---|---|---|
| `cli/` uses `gate/MitosGate/Yaml.lean` | It is trust infrastructure, refuses more than 64 KB, most `{ }` and quoted keys, which real workflows have, and imports `CodeAudit` and `Lean.Meta` | No |
| `cli/` uses `L4YAML` | 21 files, 10,832 lines. 20 s more to build on 2 threads (the cli builds in about as much), 23 MB of `.lake`. The program would not grow much, both carry Lean already. It has to be packed for `install.sh` and moved with each new Lean. The values need their lines from another pass | Not now |
| Differential test | One small script | **Yes** |

I ran it: `runsOf (yaml text)` against PyYAML 6.0.3 on 178 workflow files (15 of this repository, the others from the Go modules on this machine)
gave 411 steps and **0 differences** (spaces and line ends made equal, so a lost line end in `>` is not seen). So the reader is right on what people write.
It is wrong on what it does not know, and says nothing (bug 6f). The repair is small: a line that has `run` or `uses` in a `{ }`, with a quoted key, or with a
space before the `:` becomes a hole. If CI should not have PyYAML, `L4YAML` can be the oracle from a package of its own next to `cli/proofs`,
which can require it by path and changes nothing for an install.

## 3. Split

`Scripts.lean`: `scripts-split.py` does it. Tried: `lake --dir cli build --wfail mitos` passes, the suites `Scripts` and `First` pass (95 checks),
and `checks mitos.toml core/Mitos/Core.lean --json` on this repository is the same to the byte (181,564 bytes). Real sizes:

| File | Lines | One job | Imports |
|---|---|---|---|
| `Cli/Named.lean` | 67 | A place, what a script is, the paths of a line | Repo |
| `Cli/Word.lean` | 36 | One word as written: quotes, folder, assignment, "only CI knows it" | Repo |
| `Cli/Yaml.lean` | 72 | As much of YAML as a workflow uses | Word |
| `Cli/Steps.lean` | 45 | The steps of a workflow | Yaml |
| `Cli/Pieces.lean` | 94 | The commands of one line. Goes away with one lexer | Word |
| `Cli/Calls.lean` | 119 | What a line or a script runs of Lake | Ci, Named, Pieces |
| `Cli/CiCalls.lean` | 49 | What CI runs of Lake, with lean-action | Calls, Steps, Lake |
| `Cli/Tracked.lean` | 38 | The tracked file that a path means | Named |
| `Cli/Scripts.lean` | 121 | Follow scripts from file to file | CiCalls, Shell, Tracked |

No cycle, and `Table.lean` still imports `Cli.Scripts`. All `private` went, because the script is simple. Really needed by another file: `unquote`, `folder`, `Entry.ofStep`,
`valueAt`, `assigned`, `before`, `ciOnly`, `Piece`, `pieces`, `callsOfText`. (`shellFile` too.)

`Run.lean`, `Passed.lean` (sizes are estimates):

| File | Lines | One job |
|---|---|---|
| `Cli/Run/Verdict.lean` | 110 | `Ended`, `Folder`, `next`, `record`, `verdict`, the text of the pass file. Pure |
| `Cli/Run/True.lean` | 130 | `World`, `Reachable`, `passed_true` |
| `Cli/Run/Disk.lean` | 60 | Reads and writes a folder of a run and the pass file |
| `Cli/Run/Worker.lean` | 90 | `work`, `runner`, `launch`, `stopRuns` |
| `Cli/Run/Errors.lean` | 65 | The first errors of a log. Pure |
| `Cli/Run/Watch.lean` | 80 | Shows results until the end or the time limit |
| `Cli/Tree.lean` | 25 | `treeOf` alone. `ask`, `rules` and `doctor` trust it too, so it is no part of `run` |

`Shell.lean` becomes `Cli/Shell/Lex.lean` (about 130, with the theorem) and `Cli/Shell/Commands.lean` (about 90).
`Main.lean`: `Options` and `fromRoot` to `Cli/Options.lean` (50), and `run`'s part to `Cli/Run/Main.lean` (45). `checks` then uses the same `options`.

**Not split:** `Ci.lean` (92) and `Before.lean` (85) each do one thing. `Repo.lean`: only `clean`, `join`, `below`, `globMatch` to `Cli/Path.lean` (45), if a theorem is
wanted there. `follow` and `hidden` stay together, since one is read with the other. Not `lakeOptions` from `callOf`.

## 4. Order

| PR | What | How to see that nothing else changed | Conflicts |
|---|---|---|---|
| 1 | Repair `treeOf` (one line) and the pass file (bugs 1, 2), with cases in `Suite/Run` | The two cases are red before | None of the open issues touches `Passed.lean` |
| 2 | Split `Scripts.lean` with the script | The same lines moved, the same JSON, `Scripts`, `First`, `Checks` | None known: #1808, #1797, #1804, #1749, #1753 are about `ask` |
| 3 | `Run/Errors.lean`, `Tree.lean`, `Options.lean`: move only | Suite `Run` | `Main.lean`: #1753 adds an option to `ask`. Do `Options` after it |
| 4 | `Run/Verdict.lean` and `True.lean`. `work` and `watch` call them | Suite `Run` (110 checks) | None |
| 5 | `Shell/Lex.lean`. `shell` on top of it. Bugs 6a-6e | The `#guard`s, and old against new on the 60 scripts: each difference is looked at | None |
| 6 | `yaml` says what it does not understand (6f), Python that starts Lake in one text (6g), and the test against PyYAML | 0 differences | None |
| 7 | `pieces` and `commandsOf` on the same lexer | `setup` drafts the same table for `cli/projects` and this repository | Largest change. Alone |
| 8 | `--before` (bugs 3, 4) | New cases | None |

## 5. Bugs, each with a run

`bash scripts-bugs.sh <mitos> <empty folder>` shows them all. Output in `scripts-bugs.txt`.

1. **A false PASSED and a false COMPLETE after a quick edit** (`Passed.lean:19`). `treeOf` copies `.git/index` and the copy gets a new time. Git
   uses the time of the index to know which files it has to read again. So an edit of the same size, in the same second as the last
   `git add` or commit, is not seen until something such as `git status` writes the real index again. `mitos run` says
   `PASSED on exactly these files` and exits 0 where the check exits 1 (3 of 3). `mitos ask x.main` says COMPLETE and that `main` leads to `aaa`, next to the line `func main() { bbb() }`.
   Only for a commit or `git add` and an edit within one second, which an agent does. Repair, tried 3 of 3: `cp -p` in place of writing the bytes.
2. **A false PASSED after a command of two lines** (`Passed.lean:39`). `mitos run $'bash bad.sh\ntrue'` passes, and then `mitos run 'bash bad.sh'` says PASSED without
   running it. It exits 7. A `run = """..."""` of two lines in `mitos.toml` goes the same way.
3. **`run --before --base mian` takes HEAD without a word** (`Before.lean:56`), so a commit of the branch counts as "without your change", and it says that it fails there too. With `--base main` it passes there.
4. **`run --before` in a copy that an earlier command changed** (`Before.lean:59-64`): it only compares HEAD of the copy, and says "Before the change, at ..." about changed files.
5. **An old pass stays although an ignored file or a file in a submodule changed.** The head of `Passed.lean` says "any edit makes it old", and `README` "exactly these files". A limit of using the tree. At least the words should say so.
6. **`checks` says COMPLETE although CI runs what nobody can read.** `run: $X run` is the control, and opens the answer. These do not:
   - a. `run: ci/$X.sh`: only a word that *begins* with `$` counts (`Scripts.lean:445`).
   - b. `timeout 60 $X run`, `env -i $X run`, `function f { $X run; }`.
   - c. All after `${b#"{"}`, `$'it\'s'` or `$((b; c) | d)`: swallowed up to the end of the file.
   - d. `` `$X run` ``, and `$( )` in a here-document, in `${ }` or in arithmetic.
   - e. `bash <<E` with the script in it, and `echo $(case a in a) $X run ;; esac)`.
   - f. A step `- { run: ci/z.sh }` or `- "run": ci/z.sh` is no step, so its script is not named.
   - g. `os.system("lake test")` in Python: only `"lake"` alone in quotes counts (`Scripts.lean:499`). `README` says that a script that starts Lake opens the answer.
   Mitos's own CI has form b: `.github/scripts/units-report.sh:44` and `unit-shadow.sh:54`.
7. Small: `run '<command>' --base nosuch` ignores the base without a word. `checks --base` says "unknown option --base".

Suspected and not run: names with `"` or a tab come quoted from Git (`Repo.lean:90-98` does not use `-z`), so such a file would be left out. A `>` block with an empty line loses the line end
(`Scripts.lean:97`), so the command after it looks like an argument of the one before: `yaml` gives `echo a $x b` for it, but no whole answer was tried.
