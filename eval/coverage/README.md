# What `mitos` can follow, and what it cannot

One small program for each form of code. In each one the question is whether `start` leads to `target`. A program that gets there prints
`HIT`, so running it decides what is true, and not `mitos` or the person who wrote the case. This is about coverage only: a form counts
once, however common it is in real code.

A declaration in Lean has nothing to run. There [a small program](../../cli/Coverage/LeanJudge.lean) asks the environment that Lean built whether `start` needs
`target`, also through others, and prints `HIT`. Lean keeps no trace of some uses. Then a person decides, and the case says so with `truth: hand`.

```bash
lake --dir cli exe mitos-coverage run                    # all cases, against today.tsv. Ends with 1 if one got worse
lake --dir cli exe mitos-coverage run go/ iterator       # only the cases with one of these words in the name
lake --dir cli exe mitos-coverage run --mitos <program>  # another version of mitos
lake --dir cli exe mitos-coverage run --save <version>   # all cases, and write the results to today.tsv
lake --dir cli exe mitos-coverage project raft           # questions about a project of somebody else
lake --dir cli exe mitos-coverage list --gaps            # what mitos cannot do, without running anything
lake --dir cli exe mitos-coverage gaps                   # the same in numbers, and grouped by the reason
lake --dir cli exe mitos-coverage forms                  # which forms the compilers know, and which of them have no case
lake --dir cli exe mitos-coverage random go --seed 7     # 300 programs that nobody chose, and how many answers are wrong
```

Without `--mitos` it is the first `mitos` on PATH. `lake exe` puts the one of this checkout there, if `lake --dir cli build mitos` has built it.

It needs Lean, `mitos`, Go, Node 22.18 or later with npm, and Git. A tool that is missing is an error and never a result. Nothing is changed outside of a
temporary folder, except the readers that `mitos` builds under `~/.cache/mitos` and what Go and npm keep in their caches,
such as gRPC and the TypeScript compiler.
There is no sandbox, so read a case of somebody else before you run it.

Each case is asked twice: `mitos ask start --to target`, and `mitos ask target --back --all`. One in `go-uses/`, `go-tests/` (a use in a test), `ts-uses/`, `c-uses/` or `cpp-uses/` is about direct uses. It
is asked `mitos ask start --direct --signature` and `mitos uses target --signature`, and [the compiler decides](../../cli/Coverage/Edit.lean): `target` gets another name, and in a second
try one more parameter, and `start` is a user if it then has an error. A type of Go gets one more field in place of the parameter, and `target` can be a field. With `asks: name` only the other name counts, and `mitos uses target` is asked.

| Result | The program gets there | `mitos` says |
|---|---|---|
| `reached` | yes | yes |
| `apart` | no | no |
| `resolved` | no | no, as far as TypeScript resolves. Worse than `apart`, and better than `open` |
| `open` | either | that it does not know. Or no, as far as TypeScript resolves, with a place of the case that was not resolved |
| `too-wide` | no | yes. A name too many |
| `missed` | yes | no, or `COMPLETE` without it, or no as far as TypeScript resolves without a place of the case. **The worst one** |
| `error` | either | nothing that can be used |

A case is bad if it cannot be read, or if its program does not do what the case says. Then `mitos` is not asked, and the case has to be fixed.

[`Judge.lean`](../../cli/Coverage/Judge.lean) decides these words, and proves that `missed` is said exactly when the program gets there and `mitos` says
that it cannot, and that a loss in one direction is never hidden by a gain in the other.

## Why `mitos` cannot do it

`mitos-coverage gaps` prints how much is right, missed, open and too wide for each language and question, in percent, and then the gaps in
groups. It reads `today.tsv` and the `.tsv` of the projects, so no number is written by hand. [`Gaps.lean`](../../cli/Coverage/Gaps.lean) proves that
each gap is in exactly one group, and that the numbers of the groups, and those of a line, add up.

A group is a cause: `cause: <id>` in a case names a row of [`causes.tsv`](causes.tsv), which has the issue and one sentence. Two gaps have one cause if
one repair would close both. Without a cause the `issue` of the case counts, and without both it is "no cause yet". A percentage is about forms, and says
nothing about how often a form is in real code.

## What the compilers know

A form that nobody thought of has no case. So the compilers are asked: [`list.go`](forms/list.go) reads the nodes, types and built-in functions out of the
library of Go and the places where a value gets another type out of its compiler, [`list.mjs`](forms/list.mjs) does the same with `SyntaxKind` and the source of
the checker of TypeScript, and [`List.lean`](forms/List.lean) lists the attributes of Lean. Each form has a row in `forms/<language>.tsv`: a case that has it,
`none:` and why no code follows from it, or `-` if there is no case yet. The suite `Forms` fails if a compiler knows a form without a row, so a new version
shows what is new in it. It also looks if the case really has the form, wherever a program can see that. Nobody checks a reason after `none:` but a person.

A row says that a case has the form, and not that it is the only thing the case tests. The attributes are not all of Lean: its 1,098 kinds of syntax are not here.

## Programs that nobody chose

A person who writes a case knows what `mitos` can do. `mitos-coverage random` puts programs together by chance from a list of steps, places and calls
([`Random.lean`](../../cli/Coverage/Random.lean)). Each one is run, and what it prints decides what is true. In about a third of them `start` does not get to `target`. The same
seed gives the same programs, so take a new one to measure and an old one to compare. Then the table shows for each step in how many wrong programs it was.

```bash
lake --dir cli exe mitos-coverage random ts --seed 5000 --keep /tmp/wrong     # each wrong or open one as a case, to copy into cases/
```

In Lean there is nothing to call, so a number goes from step to step, such as an instance, a default, a macro, an option or a simp theorem
([`RandomLean.lean`](../../cli/Coverage/RandomLean.lean)), and `truth: change` decides. For C and C++ the parts are in
[`RandomC.lean`](../../cli/Coverage/RandomC.lean), and each program is compiled with Clang and run (`random c`, `random cpp`).

The list of steps comes from a person, so a rate is about these steps, and not about real code. It is no part of CI, because 300 programs take 1 to 3 minutes, and about 10 in Lean.

## Answers after an edit

`mitos` keeps what its readers found, until something that they asked the disk has another answer. If a reader forgets a question, an old answer stays, and it can say that
nothing is missing. `mitos-coverage stale` looks for that. It changes a small project by chance: a file gets another text, comes, goes or moves, also a `go.mod`, a
`tsconfig.json`, a `compile_commands.json`, a `lakefile.toml`, or a file outside of the folder. Somebody builds, or goes to another branch. After each step the answers have
to be those of a `mitos` that kept nothing.

```bash
lake --dir cli exe mitos-coverage stale ts --seed 100 --count 20 --steps 10
```

`pnpm` and `yarn` are projects too: a workspace in TypeScript, with the real install. With `--while` somebody edits while `mitos` reads. Then the answer has to be the one of before or
the one of after, or to say that files changed.

It makes each difference as small as it gets, and lists each edit once with the two answers. The places of a project and what can be there are in
[`StaleWorlds.lean`](../../cli/Coverage/StaleWorlds.lean). So it finds only what one of these places shows. The suite `Stale` runs a few steps for each language, and a reader
that forgets its questions, which has to be found.

## When `mitos` changes

The suites `CoverageTs`, `CoverageGo`, `CoverageC` and `CoverageLean` of `lake --dir cli test` run all cases with the `mitos` of the checkout, and `Coverage` those of any other language.
CI gives them a job of their own (`--part cases`). One fails if a result differs from `today.tsv`, also if it is
better, so the diff of a change shows what it does to these results. If the change is meant, write them again:

```bash
lake --dir cli build mitos      # `lake exe mitos-coverage` asks the mitos that was built last, and builds none
lake --dir cli exe mitos-coverage run --save <version>
```

`today.tsv` has what `mitos` does today, and not what it should do.

`missed` and `error` are the two worst. One in place of the other counts as worse. `--save` does not write an `error` that is not stored already, so that a
`mitos` that does not run cannot replace the results. If the fault is real, write the line by hand.

`mitos` also reads the library of Go, so a result can depend on the version of Go. `json` calls `IsZero` in a way that `mitos` follows in Go 1.24.7 and not in
1.27.5. A case like this is left out, because one stored result cannot hold for both. CI uses the version in [`.go-version`](../diff/.go-version).

What one day of work changed, for the cases, random programs and real projects, is in [`2026-12-30.md`](2026-12-30.md).

## Add a case

Put a file in a folder of `cases/`, and run with `--save`:

```text
== a.go
package main

func start() { target() }

func target() { println("HIT") }

func main() { start() }
== case
form: a plain call
true: yes
```

- `true: no` is for a program that does not get there, so that an answer that is too wide shows too. Give `target` another caller.
- In `go-uses/`, `go-tests/`, `ts-uses/`, `c-uses/` and `cpp-uses/` each line that declares the function ends with `// target`, also the one of an interface, and `start` is declared at the left
  edge. Nothing prints `HIT`.
- `asks: name` there is for "who uses it" and not "what must I edit with a new signature".
- `target: A.target` is for a name that would fit two things. `same: I.target` names the method of an interface that counts as one with it.
- `start: main` asks from another function. `cause: go-init`, `issue: #1862` and `note: …` can be left out. The cause of a gap is a row of `causes.tsv`.
- `truth: hand` is for a use that the program cannot show. Say in the `note` how you know it, such as "without target the proof fails". If the program prints
  `HIT` after all, the case is bad.
- `truth: change` is for a case in `lean/` with the line `def target : Nat := 7`. A copy gets another number there, and `start` needs `target` if it then does not
  compile, or if the program `o` (`O.lean`, which can be left out) prints something else. That also finds a use of which Lean leaves no trace.
- `compile: yes` is for a case in `ts/` that Node cannot run by only taking out the types, such as a decorator, an `enum` or JSX. The compiler
  writes JavaScript first, which `mitos` does not see.
- A case in Go is run with the version that `go.mod` asks for. A form that is newer than Go 1.24 needs a `go.mod` of its own, such as `go 1.27`.
- A case in `go-grpc/` gets a function `open`, which gives a connection to a server. The cases use the health service that comes with gRPC, so no generated
  file is here.
- A case in `http/` has `main.go`, which gives a mux to `serve`, and `web/page.ts`, which calls `start` at its end. The server really runs, and Node sends the requests of the page.
- A second file in Lean is `A/B.lean`, and `A.lean` has `import A.B`.
- `go.mod`, `lakefile.toml`, `tsconfig.json`, `package.json` and `mitos.toml` are added if the case has none.
- A row that is misspelled or there twice, and a file outside of the folder, are refused.

## The calls that a compiler wrote down

```bash
lake --dir cli exe mitos-coverage compiled go ~/etcd      # builds the checkout, and changes no file that Git tracks
lake --dir cli exe mitos-coverage compiled lean ~/cslib   # the project has to be built, and is not changed
```

It compares the links of the reader with each direct call in the object files of Go, and ends with 1 if the reader has no way for one and no hole either. Each line can go to
`mitos ask`. It finds only what the reader lacks. It says nothing of names that are too many, since a branch that a constant closes is in no object file. A call through a
value, a library and a module that does not build are not in it, and the last one is named. [`Compiled.lean`](../../cli/Coverage/Compiled.lean) proves what is listed.

The compiler of Lean keeps each call too. It copies small functions into others, so there a call counts as found if a way of any length leads to it. An `extern` and the `export`
with its C name are one call. Code that Lean makes, such as `f.match_1`, which others can share, is followed to what is in it. A name that two declarations have is left out, and what an
`initialize` or a reference runs is not in it. [`CompiledLean.lean`](../../cli/Coverage/CompiledLean.lean) shares no code with the reader.

| Checkout, 30 December 2026, one run each | Direct calls | Lacking |
|---|---|---|
| raft, without `fuzzy` and `raft-compat` | 528 | 0 |
| etcd | 6,816 | 0 |
| Prometheus | 9,563 | 0 |
| Argo CD | 15,581 | 0 |
| Mitos, `cli/` (Lean) | 2,895 | 0 |
| Batteries (Lean) | 364 | 0 |
| CSLib (Lean) | 319 | 0 |

## The calls that really ran, in TypeScript

```bash
lake --dir cli exe mitos-coverage ran ~/yaml src --tests 'npx vitest run'   # runs the tests of the project in a copy, so read them first
```

No compiler of TypeScript writes down who calls whom. So each function in these folders gets a line that writes it down, in a copy of the checkout, and the tests of the project
run there. The command ends with 1 if an answer that says it is complete lacks a call that ran. Install the packages of the project before. This sees calls through a
value, an interface or a getter too, and only those that a test runs. An answer that names nearly everything lacks nothing, so the second line of the output matters as
much: how many calls are only found by a long way, where the caller neither uses the function nor something that can be it in three steps. The calls of the tests themselves
are left out. A caller is not known behind `yield*`, a generator with `await` and in the loop of `for await`, and then nothing is written. Some tests can fail in the copy, such as one
that measures time. [`Ran.lean`](../../cli/Coverage/Ran.lean) proves what is listed, and [`ran.mjs`](../../cli/Coverage/ran.mjs) changes the files. It takes the names from the reader.

| Checkout, 30 December 2026, one run each | Calls compared | Lacking, answer complete | Lacking, answer open | Only by a long way |
|---|---|---|---|---|
| graphql-js | 3,423 | 0 | 3 | 180 |
| yaml, without the tests that need a submodule | 795 | 0 | 0 | 19 |
| zod, only `packages/zod` | 4,404 | 36 | 13 | 840 |

Nearly all of the 36 are a getter that `defineLazy` of zod makes (`ts/define-getter-key`).

## Projects of somebody else

The cases are small. [`projects/`](projects) has questions that a person asks about real code: one file for each project with its address, a commit and the
questions, and no code of it. `has` are names that are really there, and `lacks` names that are really not there. `truth` says who decided that: the
`compiler`, a `run` of the program, or a person who read the code by `hand`. [`Project.lean`](../../cli/Coverage/Project.lean) describes each row.

```bash
lake --dir cli exe mitos-coverage project raft                        # fetches this one commit
lake --dir cli exe mitos-coverage project raft --checkout ~/raft      # or takes it from a checkout, which is not changed
lake --dir cli exe mitos-coverage project raft --save <version>       # writes projects/raft.tsv
```

Each name has a result of its own, with the words above. The line `COMPLETE` says if the answer as a whole was complete (`reached`) or not (`open`). A known
gap does not fail, and a new one does. `prepare` is a command that runs in the checkout first, such as `lake build`, so read it before you run a file of
somebody else. The suite `Projects` checks only the form of the files. It fetches nothing.

| Project | Language | Notes |
|---|---|---|
| [raft](projects/raft.toml) | Go | |
| [etcd-raft](projects/etcd-raft.toml) | Go | Two answers that were too long, with a limit (`most`) |
| [prometheus](projects/prometheus.toml) | Go | |
| [etcd](projects/etcd.toml) | Go, gRPC | [what a trial showed](projects/etcd.md) |
| [argo-cd](projects/argo-cd.toml) | Go, gRPC | [what a trial showed](projects/argo-cd.md) |
| [batteries](projects/batteries.toml) | Lean | [what a trial showed](projects/batteries.md) |
| [cslib](projects/cslib.toml) | Lean, Mathlib | [what a trial showed](projects/cslib.md) |
| [go](projects/go.toml) | Go, its compiler and its library | [what it needs](projects/go.md): Go 1.27.5 on PATH, and `GOROOT=/tmp/mitos-goroot` before the command |
| [typescript](projects/typescript.toml) | TypeScript, its compiler | [what a trial showed](projects/typescript.md). 4.3 GB of memory |
| [lean4](projects/lean4.toml) | Lean, a part of its compiler | [what a trial showed](projects/lean4.md). Lean 4.37.1, and nothing is built |
| [mitos](projects/mitos.toml) | Lean, the `cli/` of this repository | [what a trial showed](projects/mitos.md). Questions that a seed picked |

## Not covered

- As cases: Connect, gRPC with generated files of a project, other libraries, `mitos checks`, `mitos uses` for Lean and with `--in`.
- `true: no` is shown by one run. That is enough only because these programs have no input.
- `today.tsv` and CI say nothing about the projects. Somebody has to run them.
- A pull request that changes only this folder does not run the suite, because CI runs it for a change of `cli/`. The run on `main` does.
