# Slice `checks`: how `mitos checks` picks what to build and test

Verdict: **ISSUES**. Revision `ab4599a426faf61a95c8ead25517a8cfb4500dd0`. Files next to this one:

| File | What it is |
|---|---|
| `checks-Plan.lean` (182 lines, no `sorry`) | `covered`, `Plan` and `reply` on the real, unchanged definitions |
| `checks-Total.lean` (251 lines, no `sorry`) | `globMatch`, `closure`, `buildOf` without `partial`, and what they never leave out |
| `checks-Links.lean` (128 lines, no `sorry`) | The pure half of `gather` as a function, and what it owes to the core |
| `checks-Diff.lean` | Old and new `buildOf`, `closure`, `globMatch` side by side: 0 differences |
| `checks-split-show.patch` | `Show.lean` cut into four files. It builds, and the answers are the same |
| `checks-bugs.sh`, `checks-bugs.txt` | Small repositories, one for each bug, and what came out |

Run a prototype: copy it into the worktree, then `lake --dir cli env lean <file>`.
Run the bugs: `bash checks-bugs.sh $W/cli/.lake/build/bin/mitos <new folder>`.

## 1. The two questions first

**Does leaving out lose a check?** The search does not. Proved on the real code: each need that `covered` drops has one that is
kept and covers it. A cycle, or two equal builds, cannot leave both out (`covered_kept`). `Plan` has each need once (`plan_perm`).
**But `Need.covers` itself is wrong in four ways**, and then `mitos run` says `PASSED` and exits 0 while the check that it left
out fails (bugs 1 to 4). So the theorem is worth having, and it is not enough. What a pass means stays with tests against Lake.

**Is a COMPLETE answer true?** From the ledger on, yes, and it is now proved up to what is run (`reply_all`). Before it, `gather`
drops facts without a hole in the places of section 4.

## 2. Responsibilities

| File | What is in it | Lines |
|---|---|---|
| `Facts.lean` | the question | 20-26 |
| | IO: documents that name a file | 47-58 |
| | IO: read all sources, in between the pure steps | 62-75, 94 |
| | pure: what a row starts from and reads | 76-88 |
| | pure: which Lean files matter | 90-93 |
| | pure: links | 95-105 |
| | pure: what opens the answer, and its words | 107-121 |
| | pure: the ledger | 122-131 |
| `Show.lean` | read the needs off the answer (`reply`) | 20-95 |
| | how strict a command is (`onlyBuilds`, `Strict`) | 100-165 |
| | which check stands in for which, and the order | 167-197 |
| | text, JSON | 97-98, 199-244 |
| `Lake.lean` | TOML helpers | 48-69 |
| | a lakefile as data; IO: read it | 21-46, 71-86; 88-106 |
| | the graph of packages and targets | 108-180 |
| `Imports.lean` | IO: read headers | 17-42 |
| | what an import means here | 44-63 |
| `Table.lean` | parse, look up; draft and print | 17-85; 87-124 |
| `Uses.lean` | what a diff touches (pure) | 30-99 |
| | who uses it; IO | 101-175 |
| `Setup.lean` | install; doctor | 16-84; 86-180 |
| | pure, inside `doctor`: which files no check builds, a `while` loop | 162-175 |
| `Main.lean` | usage, options, and one driver for each command | all |
| | pure, inside `run`: the exit code | 195-204 |

## 3. What is worth proving

By what goes wrong if the decision is wrong:

1. **`covered`, `Plan`** (a check is left out, `PASSED`). Done, on the real definitions.
   ```lean
   theorem covered_kept (h : (n, some m) ∈ covered needs) : ∃ k, (k, none) ∈ covered needs ∧ k.covers n = true
   theorem Reply.plan_perm (r) : (r.plan.all ++ r.plan.less).Perm r.needs
   theorem Reply.plan_covers (hn : n ∈ r.needs) : n ∈ r.plan.all ∨ ∃ k ∈ r.plan.all, k.covers n = true
   ```
   About 110 lines. It uses only that `covers` is transitive and holds of a need itself if anything covers it. The induction is
   on (how many needs cover this one, its place). A fix of `covers` that adds a condition of the same kind keeps the proof.
2. **`reply`** (a false COMPLETE). Done, on the real definition, about 35 lines. It joins the proved core to what is run:
   ```lean
   theorem reply_all (h : reply f passed u = some r) (hc : r.complete) (ha : Accounted f.ledger checksQuery.rels W)
     (hr : Reach checksQuery W (changed) ⟨"check", c⟩) :
     ∃ n ∈ r.needs, n.run = c ∧ (n ∈ r.plan.all ∨ ∃ k ∈ r.plan.all, k.covers n = true)
   theorem reply_uses : -- the needs (run, pr, roots, direct, own) are the same for each `Uses`
   ```
   `reply_uses` is the sentence of `Uses.lean:13`, "it never takes a check away". So `Uses.lean` needs no theorem.
3. **The ledger of `gather`** (a false COMPLETE). False for the code as it is (bug 7). True for the reshaped function:
   ```lean
   theorem Read.accounted (h : r.Honest W) : Accounted r.ledger checksQuery.rels W
   ```
   What stood in the way: it is inside an IO function, and it keeps a `HashMap` that is not needed.
4. **`buildOf`, `closure`** (a target is lost, a false COMPLETE). They were `partial`, so nothing could be said.
   ```lean
   theorem closure_all (h : Requires ps dir d) (hp : ps.find? (·.dir == d) = some p) : p ∈ closure ps dir
   theorem buildOf_roots (hg : Leads (names of the next targets) starts g) (hx : x ∈ (target g).1.roots) :
     x ∈ (buildOf ..).roots ∨ (buildOf ..).unknown ≠ []
   ```
5. **`onlyBuilds`, `Strict`, `target` (one name), `Command.targets`**: they say what Lake and a shell do. A theorem would only repeat
   them. A test that runs `lake build <name>` and compares the files it wrote is the right tool. `Suite/Checks.lean`, "Lake
   compiles what the answer says", does it for `@default` and one driver. It has to run each form of `lake help build`.

### Each `partial`

| Function | Total? | How |
|---|---|---|
| `globMatch` (`Repo.lean:62`) | yes, no proof needed | `termination_by ps xs => ps.length + xs.length` for `go` and for `name` |
| `closure` (`Lake.lean:109`) | yes | (packages not yet out, length of the list). 25 lines for the step |
| `buildOf` (`Lake.lean:143`) | yes, by another shape | One name is one step (`target`), and `reachAll` repeats it. It counts its steps, and if they run out the target is `unknown`, which opens the answer. So nothing has to be proved about how many there are |
| `checks` (`Main.lean:62`), `options` (`Main.lean:99`) | yes | on the list of arguments |
| `while` in `doctor` (`Setup.lean:167`) | yes | `reachAll`, or `ask` with `checksQuery` from the other end |

`reachAll` with its theorem is 55 lines and knows nothing of Lake. `Scripts.reach` and `follow` (another slice) have the same shape.
Compared with the old ones: 435 targets of this repository, 3,000 made-up packages with cycles, 40,000 patterns. No difference.
The bound on the steps never ran out there. That it never can is not proved, and it does not have to be.

## 4. What `gather` owes to the core

In words (`Read.Honest` in the prototype), for the code `W`:

- **Lean:** each file that a check can compile has a header, and each true import of it is among what `resolver` gives, or the header is bad.
- **Lake and `mitos.toml`:** each file that a check starts from is a `builds` link, or under a hole.
- **`mitos.toml` and scripts:** each changed file that a check reads is a `reads` link.
- **`gather` itself:** each of these facts gets into a part. This is what is proved, for the reshaped function.

One thing does not fit today. An unknown script or an unreadable command (`Facts.lean:120-121`) means that a *read* can be missing,
but its hole says `builds`. The answer still opens, because each question follows `builds`. The part "scripts" is not true
in the words of `Part.True`, though. Give these holes the relation `reads` too, before anybody proves something about that part.

**Steps that drop a fact and leave no hole:**

| Where | What is lost | Shown by a run |
|---|---|---|
| `Lake.lean:176` | `@a/B`, `@/B`, `A/File.lean`, a package that is named by its `require` | bugs 6, 8 |
| `Lake.lean:167-170` | `+Module` that is not in the package itself | bug 6 |
| `Lake.lean:117` | a required package that is not among the files of Git | bug 12 |
| `Lake.lean:98` | `lakefile.lean`, if there is a `lakefile.toml` too | bug 9 |
| `Lake.lean:102` | what `translate-config` cannot say: `target`, `extern_lib` | bug 10 |
| `Lake.lean:52, 56` | an array entry of another kind | no, by reading |
| `Lake.lean:127` | a module of a glob with no file here, such as a generated one | no, by reading |
| `Imports.lean:31` | an import without `module` in the JSON | no, by reading |
| `Imports.lean:62` | an import that fits no file here counts as from outside. That is right for libraries, and wrong for a file that Git ignores | bug 12 is one case |
| `Facts.lean:86-87` | a `lean-toolchain` above the package | bug 5 |
| `Facts.lean:123-126` | the imports of a package in a folder `checks` | bug 7 |
| `Table.lean:58` | every command of a row but the first | bug 4b |

## 5. Bugs

All by a run of the built program (`checks-bugs.sh`; the number in the script is in brackets). The first five end in a wrong `PASSED`
with exit 0, or leave a check out of a COMPLETE answer.

1. **`mitos run` leaves out `lake build` because of `lake lint`** [2, 2b]. `Command.targets` (`Ci.lean:87-90`) says that `lake lint` builds
   `@default`. `lake help lint` says: "The lint driver path on its own does not trigger a build." `mitos setup` drafts exactly these two rows
   for `leanprover/lean-action` in a project with a `lintDriver`. Then a type error gives `[passed] lake lint`, `PASSED`, exit 0,
   and `lake build` exits 1. `lake check-test` stands in for a build of the test driver in the same way [15], and builds nothing. `Package.lintDriver` is there and is not used for this.
2. **A row with tests counts as a build** [1]. `onlyBuilds` (`Show.lean:101`) looks for `;` as a word of its own.
   `lake --dir a build A; ./tests.sh` is left out, and its tests never run. The same goes for a new line, `A&&./t` and `$(...)`.
   Repair: `shell run` gives exactly one command and that is `lake build` (tried in a scratch file: right on 8 of 8 examples).
3. **A check that cannot fail stands in for one that can** [3]. `lake build A --wfail || true` and `lake build A | cat` cover `lake build`.
   Only `n` is looked at for `||` and `|`, not `m` (`Show.lean:169`).
4. **A left-out check can be the only one that reads a changed file** [4]. `Need.covers` compares `roots` and not `direct`. With a changed
   `b/lakefile.toml` that breaks b, `lake --dir b build A` is left out for `lake --dir a build --wfail`. `PASSED`, exit 0. Repair: also `n.direct ⊆ m.direct`.

   **4b. Only the first command of a row counts** [5]. `Table.parse` takes `(commandsOf run).head?` (`Table.lean:58`), and `Table.covers`
   (line 66) counts all of them as known. With the row `lake --dir a build && lake --dir b test`, a change of `b/Test.lean` does not name it.
   COMPLETE, `PASSED`, exit 0, and the row exits 1.
5. **A `lean-toolchain` above the package is read by no check** [10]. `core/` of Mitos has none of its own. `mitos checks lean-toolchain` here says
   COMPLETE and names neither `lake --dir core build --wfail` nor `cd core && lake check`. (That `elan` takes the file from a folder above is from its
   documentation. There is no `elan` in this container.)
6. **Some forms of `lake build` are dropped** [6, 7]. `@a/A` and `+A.Base` (of a required package) build in Lake and are no target here: COMPLETE.
   With `lake --dir b build @a/A --wfail` as a row, `run` says `PASSED`, exit 0, while the row exits 1.
7. **A package in a folder named `checks`** [9]. Its unit is the one of the table (`Facts.lean:105, 123`), so all of its imports are dropped, and the
   ledger says that they were read. COMPLETE with 1 check. With the folder named `c` there are 2.
8. **`A/Base.lean` as a target** [8] and **a package under the name of its `require`** [12]: Lake builds, the answer has 0 checks and is COMPLETE.
9. **Both `lakefile.lean` and `lakefile.toml`** [11]. Lake says "using lakefile.lean". `readPackages` takes the other one.
10. **A `target` or `extern_lib` in a `lakefile.lean`** [13]. `lake translate-config` drops it without a word. A changed C file has 0 checks and COMPLETE.
11. **No check of CI builds `cli/Mitos/Search.lean`**, which has `ask_isSome`, listed in the README under "What is proved". Nothing
    imports it. After `lake --dir cli build --wfail mitos-cli-test` there is no `Search.olean`. `mitos doctor` says so itself. It does compile today
    (`lake --dir cli build --wfail Mitos`). **Each theorem file that this refactor adds would have the same fate.**
12. **A required package that Git ignores** [14]: its imports are lost, COMPLETE. This is a rare layout.

In bugs 5 to 10 and 12 the text often still says `NO CHECK BUILDS OR READS`, and then `run` alone exits 3 if it ran nothing. If another
check builds the same file, nothing shows (bug 6).

Not clear: `usage` says that `run` exits 3 when "no check builds or reads what changed". It exits 0 when something ran, also if other files are stuck.

## 6. Target files

| File | One job | Lines | Imports |
|---|---|---|---|
| `Cli/Glob.lean` | patterns of paths, total | 45 | |
| `Cli/Toml.lean` | read values of a TOML file (`Lake.lean:48-69`) | 45 | |
| `Cli/Package.lean` | a lakefile as data: `Target`, `Package`, `ofToml`, `readPackages` | 90 | Toml, Repo |
| `Mitos/Closure.lean` | `reachAll` and its theorem | 60 | |
| `Cli/Targets.lean` | what a build starts from: `closure`, `globFiles`, `target`, `buildOf` | 120 | Package, Closure |
| `Cli/Modules.lean` | which file an import means: `owner?`, `sources`, `resolver` | 35 | Targets |
| `Cli/Imports.lean` | what Lean says about headers | 40 | Package |
| `Cli/Table.lean` | `mitos.toml` as rows, and what they know | 90 | Scripts, Config |
| `Cli/Draft.lean` | the first table, and its text | 50 | Table |
| `Cli/Work.lean` | from the rows to links and holes (`Facts.lean:76-88, 100-121`), pure | 90 | Table, Targets |
| `Cli/Links.lean` | `Read`, its ledger, `Read.accounted` | 125 | Modules, Imports |
| `Cli/Facts.lean` | IO only: read all, then call `Work` and `Links` | 65 | Work, Links, Draft |
| `Cli/Strict.lean` | how strict a command builds | 81 | Shell |
| `Cli/Reply.lean` | the needs of an answer | 93 | Facts, Uses |
| `Cli/Plan.lean` | which check stands in, and the order | 47 | Reply, Strict |
| `Cli/Show.lean` | text and JSON | 65 | Plan |
| `Cli/Kept.lean` | the theorems about `Plan` and `Reply` | 180 | `import all` of Reply, Plan, Strict |
| `Cli/Touched.lean` | which declarations a diff touches | 75 | Wired |
| `Cli/Uses.lean` | who uses them | 100 | Touched, Code |
| `Cli/Setup.lean` | write the first files | 85 | Facts, Reader |
| `Cli/Doctor.lean` | what cannot be read | 95 | Facts, Reader, Passed |
| `Cli/Options.lean` | the words of a command line, total | 45 | |
| `Cli/Commands/{Checks,Ask,Run,Rules}.lean` | one driver each | 45, 60, 35, 15 | Options |
| `Main.lean` | usage and the choice of a command | 65 | Commands |

`Strict`, `Reply`, `Plan`, `Show` have measured sizes: I made that cut, it builds with `--wfail`, and nothing had to become public.
The others are estimates. `Kept` needs `import all`, because `Need.covers` and the bodies of the definitions are not exported.
`Spot` (`Scripts.lean:22`) is used by `Table`, `Facts` and `Reply`. Moving it into a file of its own would free them from `Scripts`. Its owner decides.

**What I would not split:** `Reply.reply` (one walk over one answer), `Strict.ofWords` with its `#guard`s, `Reply.text` (the order of the
lines is the design), `touched` with its guards, and `Need.covers` from `covered`.

## 7. Order

| PR | What | How to show that nothing changed | Conflicts |
|---|---|---|---|
| 1 | Build all of `Mitos` and `Cli` in CI. `needs = ["mitos", "Mitos", "Cli"]` on `mitos-cli-test` in `cli/lakefile.toml` does it with no change in `.github/` (tried: then the command of CI writes `Search.olean`) | `Search.olean` is there after the CI command | none |
| 2 | Cut `Show` into Strict, Reply, Plan, Show (`checks-split-show.patch`) | the same text and JSON | low: #1808 is in Ask and Lead |
| 3 | `Kept.lean`: `covered_kept`, `plan_perm`, `plan_covers`, `reply_uses`, `reply_all` | adds a file | none |
| 4 to 6 | Bugs 1-4, each with its test. Then 4b. PR 3 says if a repair of `covers` breaks the proof | a behaviour change, on purpose | low |
| 7 | `Glob`, `Toml`, `Package`, `Targets`, `Modules` as moves | the same answers; `Suite/Checks` | #1797 reads `Repo`: low |
| 8 | `reachAll`, `target`, `buildOf`, `closure` without `partial` | `checks-Diff.lean` once, then drop the old ones | none |
| 9 | Bugs 6, 8, 9: each form of `lake help build`, with Lake as the second tool. An unknown name opens the answer | a behaviour change | none |
| 10 | `Work`, `Links`, IO-only `gather`. Bug 7 goes away with the names `/checks` and `/no package` | the same answers for other folders | none |
| 11 | `Doctor`, `Draft`, `Touched` as moves | the same | #1797 can touch `doctorCode`: after it |
| 12 | `Options`, `Commands/` | the same | #1753 adds options: after it |

Before the moves of 7 and 10, the owner of `Scripts.lean` should have moved his part, since `Table` and `Facts` import it.

## 8. What was run

- `lake --dir cli build --wfail mitos-cli-test`: 1 min 43 s with other workers on the machine.
- `lake --dir cli test -- Checks --jobs 1` before the cut: 131 checks, 0 failed.
- After the cut of `Show.lean`: the same output for all cases of `checks-bugs.sh` (without times), and for 3 questions about this repository as text and
  as JSON. `Checks` (131 checks) and `Uses` (63) passed on it. The worktree was put back afterwards.
- Not tried: the pure ledger in place of the one in `gather`, on the real program; the moves other than `Show.lean`; repairs of the bugs other than `onlyBuilds`.
