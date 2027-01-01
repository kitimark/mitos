# mitos

`mitos` follows the links of a project and says when some may be missing. It answers four questions:

- **I changed this file. What do I have to build and test?** `mitos checks`, for Lean projects.
- **Who uses this function or lemma, and what do I have to edit with it?** `mitos uses`, for Lean, Go and TypeScript.
- **What is the code of this function?** `mitos show`, by its name, for Go, TypeScript, JavaScript and Lean.
- **What does this function or operation reach, and what reaches it?** `mitos ask`, for any wiring that a project describes.
  gRPC between Go services and HTTP from a page to its server come with it, and so does Lean itself.

This is an experiment: steps 1 and 3 of [the redesign](../research_notes/redesign/README.md). Nobody uses it yet, so names and
files can change without notice. The open work is in
[its milestone](https://github.com/kitimark/mitos/milestone/23).

## Use it

```bash
curl -fsSL https://raw.githubusercontent.com/kitimark/mitos/main/cli/get.sh | bash   # a download, into ~/.local/bin
cd <your Lean project>
mitos setup            # drafts mitos.toml from CI, and installs three small skills for agents
mitos checks           # everything that changed since the main branch
mitos checks A/B.lean  # one file, also before you edit it
mitos run              # run all of these checks, one at a time, with a short result
mitos run 'lake test'  # run only this one
mitos run --before 'lake test'  # whether it also fails without your change
mitos doctor           # what it cannot read, and the Lean files that no check builds
```

The download is for Linux (x64, arm64) and macOS (arm64), and has a release for each change of `cli/` on `main`. The file for
macOS can come some hours later, and until then you get the last release that has one. `MITOS_VERSION=cli-…` takes one of them and
not the newest. `cli/install.sh` builds the program from a checkout, in seconds and without Mathlib. The
program itself runs without Lean, but `checks` needs the Lean of your project, and `ask` and `uses` need Go for Go code, and Node with
npm for TypeScript and JavaScript. If one is missing, only questions about its language have no answer.

The main branch is `origin/HEAD`, or else `main` or `master`, of `origin` first. If there is none of them, `checks` and `run` end with an error and
ask for `--base <branch>`.

An answer of `checks` starts with `COMPLETE` or `OPEN`. An open one says why. A new project starts open, until a person has read the
drafted `mitos.toml` and deleted `draft = true`. [`ask` and `uses` say more](#what-an-answer-says). [The skill for it](skills/mitos-setup/SKILL.md) explains the rest, and
[Mitos's own table](../mitos.toml) is an example.

`mitos run` shows one line for a pass. For a failure it shows the first errors and where the whole log is. Its checks go on
when the call ends or is cut off, and the same command again waits for them. What passed on exactly these files is not run
again. A change in a submodule counts too, and so do the line ends on disk, a file behind a link to outside, and a file marked with
`--assume-unchanged`. One in a file that Git ignores does not. A variable of the environment counts if its name is a word in the command or in a file of the
repository, or if Lake, Lean, Go, Node, a C compiler or the shell reads it, such as `PATH` and `GOFLAGS` ([`Cli/Around.lean`](Cli/Around.lean)): with another value the check runs again. Not seen is one that only a
package outside of the repository or a submodule reads, a name that a program puts together, and a tool that is not listed there. No value is written down, only a hash of all of them. A pass counts only if nobody wrote a file while the check ran. An edit that was
taken back is seen, by the time that the system itself writes. If `stat` does not give that time, `mitos run` ends with an error and runs nothing. So a check that writes a file of the repository again, also with the same text,
never passes here, and the answer names the file. A new file that comes and goes during a run is not seen. It exits 0 only if all passed and the list is complete. Of `lake build | tail` each part has to pass (`pipefail`).
If it ran nothing it says so and never `PASSED`, also if one of the commands has nothing to run, as `''` or `# lake build`, and it exits 3 if no check builds or reads one of the files.

`mitos setup` drafts each command of CI with its options, its arguments and the folder of its step (`working-directory` or `cd`),
and what the inputs of `leanprover/lean-action` make it run. It never drafts a program without one of its arguments, since
`lake exe mk_all` writes files and `lake exe mk_all --check` does not. If only CI knows an argument, as in `lake exe scan $MODE`,
the command is no row of the draft, and `mitos doctor` names it.

If a workflow runs something that `mitos checks` does not follow, and no row has that command, one line of the answer names it: a tool such as
`go test ./...`, a program that a step made, `! grep -r sorry src`, `test "$(lake exe m)" = 1`, a step in Python, an action of somebody else, or the file of another system such as `.gitlab-ci.yml`. The answer stays `COMPLETE`
and is not about that command. A row or `ignore` takes it off the line. Not named is what is on a written list of what checks nothing, such as
`mkdir`, `curl` or `git fetch` ([`Cli/Sorted.lean`](Cli/Sorted.lean)). On that list are `test`, `[` and a `grep` in a text from another command too, as long as that text comes from outside: `test "$CI" = true` is not named, and
`cat A.lean | grep sorry` and `n=$(git diff --name-only); [ -z "$n" ]` are. So is a program of the list that an option or its own text makes a judge, as `sha256sum -c` and `awk '/x/ { exit 1 }'`. Not named, and
so not seen, is a command that fails because a file is gone, as in `cp a b`, or because of a manifest, as in `npm ci`. A judge that gets its text through a file is not seen either.

Of Lake, `build`, `query`, `test`, `lint`, `exe` and `exec`, `lean`, `env lean`, `check`, `comparator`, `shake` and `run` are checks. `lake lint` also counts for the default
targets, because a linter often reads what they build. What `lake run <script>` builds is only in Lean code, and what `lake build $T` builds only CI knows. Such a row opens the answer, until it says
`targets = […]`, and `builds` or `reads`.

A target that only a `lakefile.lean` can say, such as `f.o` in `extraDepTargets` or `moreLinkObjs`, opens the answer of a check that
builds it. Put its name under `ignore`, and its files under `reads` of that check.

A build is left out if another check builds the same files at least as strictly. That one also has to link the same programs, to read the same changed files, and to
fail if the build fails: `lake build || true` and `lake lint` stand in for nothing. `lake build --wfail` stays next to `lake test`,
because the tests pass with a warning. `-K` and `-R` have to be the same on both, and an option that `mitos` does not know, or a
facet such as `Lib:docs`, keeps both.

`--before` runs a command on the files from where the change began, in a Git worktree under `~/.cache/mitos` that is deleted
afterwards. What Lake built is copied there. The packages of `.lake` are shared, if both sides want the same versions and the same Lean.

## What an answer says

`ask`, `ask --to` and `uses` have one form. This is `mitos uses raft.RaftState.String` on the main module of hashicorp/raft, with some lines left out (`…`). If a link can be missing, the places follow after `?`:

```text
raft.RaftState.String, who uses it: 4 users, and 8 in tests
missing: none
wrong: can be for 11 of 12 names: the code gets there only through an interface or a stored function, or a library gets the value
  written
    raft.Raft.Stats  api.go:1215   "state":                r.getState().String(),
  fits
    raft.Raft.String  api.go:1171   return fmt.Sprintf("Node at %s [%v]", r.localAddr, r.getState())
    raft.Raft.setState  raft.go:2180   r.observe(state)
    raft.cluster.GetInState  testing.go:412 (and 472, 483, 484)   c.logger.Info("starting stability test", "raft-state", s)
  in tests
    raft.WaitFor  integ_test.go:137 [fits]   return fmt.Errorf("failed to transition to state %v", state)
    …
basis: Go's type checker (go1.27.5, linux/amd64, with tests); walk proved, readers tested
```

| Line | It says | What is proved |
|---|---|---|
| `missing: none` | The walk met no place where a link can be missing | Then the code lacks what the answer lacks, if the readers told the truth |
| `missing: none that TypeScript resolves` | What the type checker resolves is listed, and the places after `?` were not resolved | Each place that a reader names is in the answer (`lacks_resolved`, `walkLacks_resolved`). See below |
| `missing: none, unless …` | The same as `none`, if this sentence is true. It is about a library or a language, and you check it once | The same, if the sentence belongs to a place that a reader found. See below for the two that do not |
| `missing: can be` | A link can be missing at the places after `?`. Those that say the name come first, then those whose line or file has it | What is missing is behind one of them |
| `wrong: none` | The code writes each name. For Lean: a compiled term has it | A way of such links leads to each |
| `wrong: can be for …` | Some names need a link that only fits. They are in the group `fits` | They have no way of written links |
| `wrong: likely for …` | Some need one of more than 10 that fit, an interceptor or code for tests. They are in the group `wide` | They have no better way |

**For TypeScript and JavaScript `mitos uses` never says a plain "none".** It says `missing: none that TypeScript resolves`: each reference that the type checker resolves is listed, with each of its lines.
Then come the places that were not resolved and can reach the name, one line for each kind, with their number and the nearest one, such as `a module is loaded there, and nobody knows which one or what is in it (4 places): src/load.ts:9 …`.
A place is each one where the name is written as a member, in a pattern or as a text of its own and the checker does not say what it is, each key that the code makes, and each module that is not found.
Not seen is a name inside of a longer text that runs, as in `setTimeout("run()")`, `globalThis.eval`, `vm`, a `Worker` with a text or `node -e`, a script in a page, and a file outside of the project. In the JSON the word is `resolved` and `complete` is false.
An answer about Go says `none that Go resolves` in the same way if a file or a package is missing or has an error. Else a plain "none" has one limit: what a library finds by a name in a text, with `reflect`, `plugin.Lookup`,
`json.Unmarshal` or a template, is followed only in [some forms](#how-good-the-grpc-reader-is).
And if a file that somebody generates is not there and nothing asks for a name of it, such as one with only a `func init()`, Go gives no error, and nobody sees that it is gone.

**`mitos ask` is never surer.** A walk that goes through a name of TypeScript says the same words, with the places that it met, the nearest first, and `mitos uses <name>` has those of one name. `mitos ask A --to B` says `no, as far as TypeScript
resolves`, if both ends come to a name of TypeScript or to an open place. One end that comes to neither is enough for a plain `no` (`settle_plain`, `side_settled`). In the JSON `leads` is `unknown` then and `complete` is false, so a program does not take it for a "no". If the walk also meets a hole of another kind, such as a call of a value whose type is `any`, the answer is `can be`, and one line
counts the places that were not resolved.

In some forms the words are all that `ask` says: a call `x.f()` comes to something that the type of `x` does not say, and no place is named, since each call of a member is such a place. 19 cases in `eval/coverage/cases/ts/` have them, and count as `missed`:

- The type says something else than the value: a list of dogs that gets a cat through an `Animal[]`, a field that is written through a wider type, a type that was narrowed before a call changed the value, `declare` with another type,
  a cast to a type with one more member, and an `unknown` that two generic functions give back as `T` (`unsound-*`, `lands-cast-more`, `unknown-as-twice`).
- Who calls a function decides its `this` or its arguments: `list.forEach(f, x)`, `Reflect.apply(f, x, [])`, `o["f"]()`, `f.bind(null, 1).bind(null, x)`, `bind` with a rest parameter and `f.call(null, ...list)` (`lands-this-*`, `lands-bind-*`, `lands-call-spread`).
- A slot is filled in a way that the reader does not follow: `for (o.f of list)`, `[this.f] = list`, `signal.onabort = f`, `Error.prepareStackTrace`, and a getter that is defined on an `any`, on a type of a library or by a function that was handed on
  (`fill-*`, `event-onabort`, `library-stack-trace`, `define-getter-*`, `getter-any-other-member`).

No reader says which operation a request in Go is, such as `http.Get(url)`, `http.Redirect` or the `httptest.NewRequest` of a test. Each one is a doubt in the part `over HTTP`, and who asks for an operation gets it under `missing`
(`unnamed_open`). A file that no reader reads, such as a script or a page in HTML, can send a request too. If it writes the last part of the path, after a `/` or in quotes, it is named in the same way
(`strays_all`). The clients are a [written list](Cli/RuleBook.lean), so a library that is not on it is not seen. Not seen either is a request in YAML, JSON or Markdown, such as a `curl` in the settings of CI or a
probe in a manifest, and one in test data. The text has the places of one sort in one line, with a count and the first three. With `--all` each of them stands at the end, behind all names, so no name is cut for one. `--json` has each.
`ends at HTTP, which is not followed` is the second line if the question is what an operation of HTTP reaches, and its handler sends a request of its own. It names the first place.
In TypeScript a request is followed to its operation, such as `GET /api/users/{}`. If that is not known, the request is a doubt in the part `over HTTP`.

Two sentences belong to no place: "the code hands it on as data" and "Lean takes it by itself". No reader looks for such links, so nothing is proved about them, and
`complete` can be true next to them. The proofs speak of all other links, and `lacks_also` says that an answer which needs such a sentence has it.

The first line has two numbers if there are more names than an answer lists and the code writes less than half of them, as in `30 names written, and 3069 names less sure`.

A `written` name can still be wrong for the program: the line is there, and nobody checked its conditions. **The word "proved" stands only next to the walk.** That a
reader tells the truth is tested.

`ask` and `uses` end with 0 for each answer, and with 1 on an error. At most 25 names of the program and 5 of tests have a line, the surest first. An answer has at most 200 lines and 20,000 characters before `next` and `basis`, also with `--all`, and then its second and its last line say how many lines are left (`topped_says`). `--json` has no limit. With `--json` the same lines are
under `question`, `missing`, `wrong`, `groups`, `next` and `basis`, and each name has its `grade`. `complete` is true exactly if the walk met no place where a
link can be missing. [`RuleBook.lean`](Cli/RuleBook.lean) has each sentence, and [`Graded.lean`](Cli/Graded.lean) says which link and which reason gets which.

**One call can ask about several names**, as in `mitos uses Raft.Apply Raft.Barrier`. The project is read once, and `--json` then gives a list. The end of a name is enough.
A name that is not there takes no answer away from the others. Then the call ends with 1.

## Ask who uses it, before you change it

```bash
mitos uses Step.joins --in core/Mitos/Core   # each direct use in one folder, or in one file
mitos uses Step.joins --in core --in cli/Main.lean   # in any of these folders and files
mitos uses EtcdServer.Range                  # in all of the project
mitos uses EtcdServer.Range --signature      # all that you have to edit with a new signature
```

Each direct use has its file, its line and its line of code. `mitos uses X` is short for
`mitos ask X --back --direct`: while you edit, a longer question is one that nobody asks. `--direct` and `--in` work alone too. `ask X --direct`
is what X itself uses. `ask X --back --in folder` shows only what is in the folder, and says `missing: none` only if that is so for the whole walk,
because a way can leave the folder and come back.

**`who uses it in core/Mitos/Core`, with `missing: none`,** says that no direct use from this folder is missing, and nothing about other folders
or further steps. A file elsewhere that nobody could read does not matter then. One in the folder can hide a use, if it can use the
name. A name whose file nobody knows counts as in each folder. An operation has no file, so it stands apart.

**What counts as direct in Lean.** What a declaration uses in its type, its value or its proof, also if a tactic put it there.

- A helper that Lean makes counts as the declaration that it is made for, on both sides: `f.eq_1`, `f.match_1`, `f._proof_1`, `T.rec_1`. So a proof
  with `simp only [f]` uses `f`, and what `g._proof_1` needs is used by `g`. A `match` that two declarations share is a use of what is in it, for
  both, and not of the declaration that it is named after.
- A field or a constructor counts as its structure: `uses Box` has those that use `Box.size`, and `uses Box.size` only these.
- An `example` or a `#guard` has no name. If it writes the name, the use has the name of the file. If it can use it without that, it opens the answer.

**What counts as direct in Go and TypeScript.** Who calls or names it, and who can get to it in one step when the code runs:

- For a method, also who calls it through an interface that it is behind. For a method of an interface, also who calls one that is behind it.
- For a function, also who calls the field, the variable or the parameter that it is put into.

Another method behind the same interface is another thing, and so is another function in the same variable. Who uses only these stands in no list.
The answer has one line with their number, and in the JSON they are under `only_same_signature`.

**`--signature` asks what you have to edit with a new signature.** Then all that needs the same signature counts as one:

- A method, each method of an interface that it is behind, and each other method behind one of these, and so on. The answer lists them, and then
  who calls any of them.
- A function, and the field, variable or parameter that it is put into, with the other functions that are put there. In Go so do two functions that one
  function gives back, or that one of its variables can hold: `pick(result)`, `main(variable m)`. In TypeScript the function
  with the parameter stands for it, unless it only calls the parameter, so there the list can be longer than what you have to edit.
  A function without a name that is put there counts by itself, such as `Story.func1`, and the one around it is listed as its user.

Both stop at code outside of the repository, such as `error.Error`: that one cannot change. The answer says how many uses it has, and
`mitos uses error.Error` lists them.

[It is proved](Cli/Proofs/Apart.lean) that the two parts of the first answer together have each row of the second one, a row being a user and a line.

**A type or a field of Go** is a thing to ask about too: `mitos uses app.Server` has each function, variable and type that writes the type, builds a value of it or selects one of its
fields, and `mitos uses app.Server.Addr` only those of the field. Who only calls a method of the type is not there. Other questions than `mitos uses` do not know types of Go.

**In Go each line that uses it is there:** `raft.Raft.runCandidate  raft.go:334 (and 369, 383)`. A line in a function without a name counts for the function around it. The lines
where it calls itself are listed apart, under `itself` in the JSON. In TypeScript each line is there too. In Lean a user is there with the first line only.

**Tests come after the program**, as `2 in tests`. These are the files `_test.go` and packages that only tests import, and in the JSON
a use has `"test": true`. For TypeScript they stand among the others. Go's tests are read for this question only, since the first answer then takes up to two and a half times as
long, and a walk of `mitos ask` must not go through a mock. If a test needs a package that nobody finds, its module is read without tests. `mitos ask TestGet --direct` says what a test uses.

**Code for another system is not read**, and neither is a test that a build tag leaves out. The answer names the tag, and `GOFLAGS=-tags=e2e mitos uses X` reads those tests too. If one in the folder has the word of the name, the answer says that a use can be missing, and shows
these lines. A word that is only in a comment does not count, and neither does one with a small letter in another folder.

**Checked on 29 Dec 2026**, for the question with `--signature`, against a Lean script on the compiled files and against `gopls references`, for 30 names each, in all of the project and
in some folders: no use was missing in the 76 of 101 answers about
Lean and the 61 of 112 about etcd that had no hole. All that the open ones did not list was in tests of Go, which were not read then.

**Checked again on 30 Dec 2026, each line and with tests,** against `gopls references` for 160 functions of raft, etcd and Prometheus: of 1,253 lines, 605 of
them in tests, all are there but for the calls through an interface of a library, such as `io.Closer`, which the answer names and does not list.

## What a change touches

`mitos impact` takes what is not committed, or a range such as `main...HEAD`, and says in one call which declarations changed and which theorems, tests, programs and checks come to them. It asks
over what runs and over who names what. For TypeScript it follows only names, and with `--all` values too. A test that starts a program is followed only over a `[[link]]`, and else it
stands under `NOT KNOWN`, as does all that no reader has. It never says that a test can be left out.

## What nobody uses

`mitos unused <folder>` lists the names that nobody was found to come to, from each `main`, test, theorem and exported name of Go, or from the names after `--from`. It follows who names
what, so what only a signature or the statement of a theorem has is used. It is an experiment and no proof. It does not see a use by a name that only a run knows, by a library that asks
for a method, or by code outside, such as what a `package.json` exports. So ask `mitos uses` before you delete one.

## Read a function by its name

```bash
mitos show Server.Get                 # the whole function, with its comment, its attributes and line numbers
mitos show app/server.go:120          # the declaration around this line
mitos show Server.Get app.Config Run  # several in one call, each only once
mitos show app/server.go:10-90        # all that has one of these lines
```

The names are those of `mitos uses`, and the end of one is enough. If it fits more than one, each is shown, or as many as
fit in 120 lines, and the others are named. A name that is a letter or two away is shown too. It works for
functions, methods, types, constants and variables, for the fields of a type, a class or a constant object, and by a line also for a test such as `it("works", …)`.
A constructor or a `where` function of Lean has no place of its own, so you get what it is in. Of a declaration with more than 400 lines (`--max`) you get the first ones, and the last line
has the call for the rest.

It needs no build, no `mitos.toml` and no `--use`. It reads the files as they are now, and keeps nothing. It has no type checker, so a name that only the compiler makes, such as
one from `@[to_additive]`, is not found.

**A file that does not compile is no problem.** If it has a syntax error, each declaration is read alone, so the error stays in the one that has it. Where a start or an end is a guess, a line
with `?` says so. How often that line is lacking was tried with one random change in a correct file, on 31 December 2026:

| Language | Files with an error | Shown without `?` | Of these, with other lines than before |
|---|---|---|---|
| Go | 1,590 | 23,793 | 0 |
| TypeScript | 2,579 | 24,387 | 0 |
| Lean | 4,028 changed | 75,002 | 150 |

Nothing here says where an error is in Lean, and a library can add commands, so a strange line alone is no reason for a `?`. In 115 of the 150 the whole first line of the next declaration
was gone, and its rest is shown as a part of the one before it. No correct file gets a `?` that way: in Mathlib, CSLib, Batteries and Lean's own library, 393,876 declarations and
commands, what finds damage changes no last line, no name and no `?`.

A declaration of more than 400 lines or 20,000 signs is cut, and `--all` shows the rest. In Prometheus, raft, Renovate and zod one of 200 is longer.

| Project | One name, or a line | A name in hundreds of files |
|---|---|---|
| Prometheus, 790 files of Go | 0.05 to 0.1 s | 0.3 s |
| Renovate, 2,994 files of TypeScript | 0.3 s | 0.7 to 1.4 s |
| Batteries, 301 files of Lean | 0.05 s | 0.1 s |

That is the median of 9 runs on 4 cores. The first call for Go or TypeScript also builds a small reader, which took 4 s and 2 s with a full cache of npm and an empty one of Go.
The lines were compared with what the compilers say, on 31 December 2026:

| Project | Who says it | The same |
|---|---|---|
| Prometheus and raft | `go/ast`, each function | 11,889 of 11,889 |
| Renovate and zod | the outline of TypeScript's language service, each function, class and interface | 9,714 of 9,795. The rest are functions in an argument or a statement, which have no name in `mitos` |
| Batteries, and `cli/` here | the ranges that Lean kept | 5,466 of 5,466 |
| Lean's own library | the same | 85,940 of 85,952. The rest is made by `attribute` and other commands |

## Ask how services are wired

```bash
mitos ask server/application.Server.Get                     # what it reaches, through each service
mitos ask RepoServerService/GenerateManifest --back         # what reaches it
mitos ask GenerateManifest --to lsLargeFiles                # whether the first leads to the second, and how
mitos rules                                                 # whether the project's own rules hold
```

**An operation can have a dot in place of the slash:** `RepoServerService.GenerateManifest`. If a method has this name too, `mitos` asks which one is meant.

**Other forms of a name** work if nothing has the name as it is typed: `(*Server).Get`, `Server.Get()`, `Server#Get`, the import path of Go
(`example.com/shop/app.Server.Get`), and a file with a name in it (`web/src/orders.ts:submit`). If more than one thing fits, `mitos` asks which. If nothing does, it
shows at most five names: those with the same last part first, and then those that are a letter or two away.

`--to` answers `yes` with each step of a way and its line of code, `no` if no link can be missing, or `not known`. It shows a way of links that the code writes if there
is one, also if one that is less sure is shorter. A step with `~` only fits, and one with `≈` is one of many. One end that
was read whole is enough for a `no`. A name with a `*` also stands for names in a file that nobody could read, so then it has to
be the other end. This goes for a rule too. `yes` says that there is such a way in the code, and not that a run takes it: a function
can come to the next one only for some inputs. In Go and TypeScript
only calls count. What goes through a queue, a log, a database or HTTP that mitos does not know is not followed, so there it is `no, unless the code hands it on as data`. A `[[link]]` adds it.

**No `mitos.toml` is needed to ask.** If neither its `use` nor `--use` says what to read, `mitos` takes the languages that are here, and one line on stderr says which.
One with less than a tenth of the files of the largest waits, so a small helper program makes no question slow. It is read if a name is not found without it or has a `*`, and
the line says when it was not. `mitos rules` always reads all. The rule is in [`Cli/Languages.lean`](Cli/Languages.lean): what a person says wins, and no file
of a language that has a reader is left out without a word: it is read, or the line names the language and says why not, such as `Lean (no lean-toolchain)`. It is also read if `--in` names a folder or file with code of it. If the name was found and
stands as a word in a file of the language that waits, the answer is about the other language, and the line names that file. One that Git ignores is not searched.
If both were read and both have the name, `mitos` asks which one is meant: `declaration:two` or `code:tool.two`.
**What nobody read is no `none`.** With `--in`, each file there that no reader has read and that has the word is named, and the answer says `missing: can be`: Python, a script
without an ending, Go that `use = ["lean"]` leaves out, or Lean that is not built. So it does if no file of the folder was read. Left out are only files that are no code, such as
Markdown and JSON ([`noCode`](Cli/Languages.lean)), and the tests of Go where the last line of the answer says `without tests`. `ask X` goes forward and does not depend on who
writes `X`, so there only a folder of which no file was read counts. This holds with a `use` line too ([`Cli/Unread.lean`](Cli/Unread.lean)). It does not hold with an extension of your own, since that
can read any file. Without `--in`, such files are in `--json` (`files_not_read`, and `not_read` for the languages), and the answer names a file that could not be read, such as Lean that is not
built, and a reader that failed. A name that is not found and stands in such a file is "not known". TypeScript needs no `tsconfig.json`.

The configuration is `mitos.toml` and nothing else. gRPC is [five rows](wiring/grpc.toml) in the same form that a project uses:

```toml
use = ["grpc"]

[[wire]]                 # code publishes a topic
from = "code"
follow = "publishes"
to = "topic"

[[wire]]                 # a topic leads to the code that handles it
from = "topic"
follow = "handles"
back = true              # the link points from the code to the topic
to = "code"

[[rule]]
says = "a refund never charges"
from = "web.Refund"
never = ["Service.Charge"]
```

A wire `from = "code at the start"` is followed only from the code that a question is about, and not from code that the walk comes to.
The second name is never shown.

A few links can be written by hand as `[[link]]` with `rel`, `from`, `to` and `at`. `complete = ["publishes"]` says that all of that
relation are written there. A rule is `[holds]`, `[BROKEN]` with the way, or `[not known]` when the answer is open. Over code of TypeScript it is `[holds, as far as TypeScript resolves]`,
and `mitos rules` ends as if it held.

## Ask what a web page reaches

```bash
mitos ask web/src/rules.load --to api.API.rules   # whether this page comes to this handler, and how
mitos ask api.API.rules --back                    # which pages come to it
mitos ask "GET /api/v1/rules" --back              # who sends this. The name has a space, so put it in quotes
mitos uses "GET /api/v1/rules/{}"                 # only who sends it directly
```

This is on wherever Go or TypeScript is followed: `use = ["grpc"]` brings [`http`](wiring/http.toml). An operation is the method and the path: `GET /api/v1/rules/{}`. `{}` is one part that only the run knows, `{**}` one or more parts, and `*` in place of the method each
method. A question can also write it as code does (`/rules/:id`, `GET /rules/{id}`), or give a path that comes to it (`/rules/5`). The reader of each language prints what its own side sends or serves, and [`Cli/Route.lean`](Cli/Route.lean) decides which of them meet:

| The page sends | The server has | The answer |
|---|---|---|
| `GET /rules/5` | `GET /rules/{}` | `written`: the route takes each such request, and no narrower route is known |
| `GET /rules/{}` | `GET /rules/new` | `fits`: some of these requests go there |
| `GET /rules/new` | `GET /rules/new` and `GET /rules/{}` | `written` for the first one, `fits` for the wider one. Go takes the narrowest route, and other routers take the first |
| `GET /{prefix}/rules` | `GET /rules` | `fits`: a prefix that only the run knows can stand in front |
| `GET /{prefix}/rules` | `GET /assets/{**}` | `wide`: only if the prefix happens to be `assets` |
| `GET /rules` | `GET /rules/` or `GET /rules/{**}` | `fits`: Go sends such a request on to `/rules/`, and other routers do not |
| `GET /rules` | `GET /rules` and `* /{**}` | `wide` for the second one: a page for all that is left is not meant if another route is there |
| `HEAD /rules` | `GET /rules` | `fits`: Go and most others answer it there |
| `GET /rules` | `POST /rules` | no link |

[It is proved](Cli/Proofs/Route.lean) that a route is left out exactly if it takes no request that the page can send. A request is modelled as a
method and the decoded parts of its path, and it is taken for granted that a value in `{}` is not empty and has no `/`. If no code that was read serves an operation, the answer says so under
`DEAD END`. A route that nobody here calls has no such line, since most servers have clients elsewhere. A server in Python or Java is not read, so that is no proof that nobody does. A gateway that makes a call of gRPC out of a request is one more step, `forwards`. Two servers with the same route are both in the answer, since no reader knows
which address a page asks.

**The calls that a person looks for come first**, before the line with `missing`:

```text
same path: 1 call that writes the path of a route. Not certain: it can be another server, a prefix can change the path, a router can take another route first, or a step to the call only fits.
  RulesPage.RulesPage  web/ui/mantine-ui/src/pages/RulesPage.tsx:102  GET /api/v1/rules => web/api/v1.API.rules
```

`same path` is a request whose path has each part of the route: the same text, or a value where the route has `{}`. A prefix that only the run knows can stand in front. So the
grade of such a name can be `fits`, and it stays so in the lists below. A part that only the run knows and the route writes out is a guess, and so is a route with `{**}`: neither is among them. Forward each route has one line, and `also` names others that send it. Backward each sender has a line for each route.
Below stands who calls the sender (`called by`), and who calls those whose name begins with a small letter (`and these by`), since a stored function or a hook is not yet the page. Each list has at most five names and then a
count, also of those in tests, and `[fits]` where the step only fits. Forward there are the calls that the code comes to by written steps, without who calls them, and a count of the others. It is proved that the route takes
such a request (`same_takes`), and that no other route with this path is narrower (`likely_narrowest`).

**All that comes over HTTP stands apart, at the end of an answer to `mitos ask`:**

```text
over HTTP: 55 operations, 235 names more. Links can be missing there, for 1228 reasons (--all)
  operation GET /api/v1/rules  web/api/v1/api.go:550
    operation GET /{prefix}/api/v1/rules  web/ui/mantine-ui/src/pages/RulesPage.tsx:102 [fits]
      => web/ui/mantine-ui/src/pages/RulesPage.RulesPage  web/ui/mantine-ui/src/pages/RulesPage.tsx:102
```

If a link can be missing there, the first lines say both: `missing: none in the code; over HTTP can be, for 78 reasons (below)`.
So a page that is hard to read takes nothing from what is known of the calls: `missing: none` in the first lines is about all ways without a step over HTTP, and [it is proved](Cli/Claims.lean)
(`ask_calls`). In the JSON this part is `over_http`, with a `complete` of its own. `mitos uses` leaves it out, and a question about an operation of HTTP or with `--to` follows HTTP like any other link.
A route that is computed keeps this part open, and so does a computed call with `--back`. A client or a router that no reader knows is not seen, and `basis` says so. Not seen either is a host, a proxy that changes the path, or a condition on a header. A `[[link]]` with `sends`, `serves` or `forwards` adds one:

```toml
[[link]]
rel = "serves"
from = "api.API.rules"
to = "GET /api/v1/rules"
```

## Ask what uses a Lean declaration

```bash
mitos ask Toy.two_eq --back   # each theorem and definition that rests on it, in every package
```

The answer shows the definition, the line of each direct use, and the names of those that use it through others. If the
source does not write the name, as with an instance or an inferred type, it is the head of the user. A part of a structure
counts as the structure. If a file could not be followed, its lines with the same word are listed too, as text and
not as proof. They never make an answer say `missing: none`.

The project has to be built. [The reader](readers/lean/Main.lean) takes the names from the compiled files, so a lemma that only a
tactic used is there too. It is built once with the Lean of your project, since another Lean cannot read its files. In the JSON
`rel` says how one uses the other: `states` in its type, `computes` in its value, `proves` in its proof, `names` if only the
source does, and `runs` if no term names it and the compiled program runs it. So the first three say what a declaration rests on, and `runs` adds
what stands in its place in a program: the function with the same C name, what `implemented_by` and `csimp` put there, what `initialize` puts into a
value or a reference, and for `main` what `initialize` runs first. The entries of the compiler say so, and nothing of the project runs for it.

| This opens the answer | Because |
|---|---|
| A file that is not built and can import the name, also through other files, if its text has the name or if the name can act there without its text, as below | Nobody knows what it uses |
| A file that changed since it was built, and each file built on it | Nobody knows what it uses now |
| A file that can import the name and has an `example`, a `#guard` or another command, if the name can act there without its text, as below | Lean checks the command and forgets what it used |
| A `simp` or `norm_cast` theorem that holds by `rfl`, one in a simp set of your own, or a `simproc`, together with a proof below it or in a file that took something from its file | `simp` leaves no trace of it. For `shake`, Lean writes down from which file `simp` took one. A Lean that does not write it down has each proof that imports it |
| A coercion, or an instance that `deriving` or `inferInstanceAs` copies, together with a declaration that gets to what it needs | Lean unfolds it, and nothing in the declaration names it. For its command `shake`, Lean writes down from which module a file has unfolded something, so only those files count, and in them only a declaration that has what the coercion unfolds to, or a proof or a type in which that can get lost. Lean does not write this down for a `deriving` and a `unif_hint`. In a plain declaration what the coercion leaves is counted: as often as the source writes it, and it was not used; more often than that, and it is a link |
| An elaborator or a macro of the project that computes with a name, such as `elab "size" : term => return mkStrLit (toString n)`, together with a declaration that has the signs of its syntax | Lean keeps what it gave back, and not that it ran. A macro that only writes other code, such as a `notation`, is no reason: a declaration `names` the syntax that it is written with, and that leads to what the macro writes |
| An `@[extern]` function that code in C of the project has, together with what is exported and has its C name in such code | C code can call it. Mitos does not read C, only its words |
| An elaborator of the project that looks a declaration up by a name, together with a declaration that writes such a name, also in a text | Lean does not say what it looked up |
| An elaborator of the project that looks through all declarations, together with a declaration that has the signs of its syntax | It can be each one that the file imports |
| An elaborator of the project that reads an extension of the project, together with a declaration that has the signs of its syntax | What a command of the project keeps there can be each name that such a command writes |
| `set_option` of an option of the project without `in`, together with each declaration below it, and a `deriving` with a deriving handler of the project, unless the project has only that one and it names only this class | Lean does not say if the option changed something, or which handler ran |
| A pass of the compiler, a function that suggests theorems, or a `cbv_simproc` of the project, together with each declaration that has code, asks for suggestions, or writes `cbv`, in a file that imports it | The attribute alone makes Lean run it |
| A command such as `register_sym_simp fast where post := mine`, where `mine` is a syntax of the project, together with a declaration that writes a word of it | Lean keeps what `mine` does under the name `fast`, and that is no declaration |
| A function of the project with a `builtin_` attribute, together with a declaration that uses a reference of Lean | Lean puts the function into such a reference |
| A declaration that has the signs of a syntax of the project, if Lean itself has a syntax with each of them too, such as `tac <;> [tac]` | Nobody says which of the two it is |
| A declaration that an attribute made from another one, without a place in the source | Lean does not say what it was made from. With a place, as `@[to_additive]` gives it, the copy depends on the original |

A file can use a name that it does not write in two ways: through a name that it does write, which the links show, or because
something registered the name for Lean. A registered name can act only if the file gets to what it needs, through what it writes and
what these names have in their types and values:

| Registered | It can act in a file that gets to |
|---|---|
| A field or a constructor of `Foo`, a helper such as `f.go` | `Foo`, or `f` |
| An instance `BEq Foo` | `Foo`. What the class gives back does not count, as `Foo` in `HAdd String Nat Foo` |
| A theorem for `simp`, `grind`, `ext`, `rfl` or `csimp` | each name of the project in its pattern, as Lean keeps it |
| A default instance, a pattern without a name of the project, any other attribute, what a macro writes | nothing, so it always can |

A file with `exact?`, `apply?`, `rw?`, `try?`, `hint` or `+suggestions` in a command, or one that is not built and has one of them, can
use every name that it imports.

This was measured in two ways, on this repository, Batteries and CSLib. First, 9,143 commands were elaborated again, and all that is
left in their terms was compared with the rule: of 25,093 uses of a name of the project, 0 are missed. Then the 1,250 built files were
taken as if they were not built: of 35,076 uses of a name of another file, 10,572 are not in the text, and the rule has all but 3.
These are lemmas such as `guard.congr_simp`, which Lean makes about a function of its own, in a file that the user does not import.
Neither can see a name that Lean takes and that leaves nothing in a term, or a way to write code that these projects do not have.

A module can come from the package itself, from one that its `lake-manifest.json` or its `lakefile` names, and from the packages that
need this one or are around it. If one of these has a file for it, no other one counts. So test data with a `Main.lean` of its own does
not open the answers about another `Main.lean`. A file is only left out if all of this is understood. One package with a link in the
file system, an override, a folder in a clone, or a path put together in its `lakefile.lean` is enough for each file of that name to count.

Two files can have one name, such as the `main` of two programs. Then each is shown with its file: `cli/Main.lean/main`.
A file with an error in its imports does not count, because Lean does not compile it.

**Lean can use some names without a trace,** such as an instance or a `simp` theorem. An answer about who uses one of them says
`missing: none, unless Lean takes it by itself`, and the JSON has it under `not_followed`. So does a `no` to such a name, and a rule with it under `never` has the line of the reader. These ways are followed:

- An `example`, a `#guard` and other commands that Lean checks and forgets, a file that is not built, and a file that Git ignores.
- `simp` and `norm_cast` by `rfl`, also with a simp set or a `simproc` of the project, `exact?` and others that try each theorem, `#lint` and `#grind_lint`.
- An option of the project, a deriving handler, and an elaborator that looks up a name or reads an extension.
- The syntax of the project that a declaration is written with, if it has a sign that Lean itself lacks. What a macro, a notation or an elaborator writes, and the default of an argument such as `(h : a = b := by simp)`.
- A coercion, also a local one, a `unif_hint`, and an instance that `deriving` or `inferInstanceAs` copies.

**Not seen, and only that line says so:**

- A changed option in a lakefile.
- A name that a tactic makes from a text while it runs, and a command that goes through all declarations by itself, such as a `run_cmd`
  with `getEnv`.
- An instance that only a macro of the project copies.
- What code in C outside of the project calls, and who starts a function that is no `main`: what `initialize` runs is shown for `main`.
- A `macro_rules` for a syntax. It is not listed as a user of that syntax.
- A coercion in a type that is written for a term by a macro. In the source, as in `(x : t)`, it is seen.

Names of Lean and of libraries are left out.

On this repository (543 built files, 243,000 lines from the reader) reading takes 10 seconds, once for each build, and a question 1 to 4. For 797 definitions with
9,416 users the reader and Lean's own environment agree. The reader counts what Lean makes for a type, such as `rec_1`, as a part of it.

## Write an extension in Lean

For a private library, another language or a file format of your own. It is a Lake package with a program `extension`, and
`extensions = ["tools/acme"]` in `mitos.toml` turns it on. [`examples/acme`](examples/acme) is a whole one.

| You write | What it is |
|---|---|
| `files`, `calls` | What you want to read: files by pattern, and calls of functions by name. Go's type checker resolves the calls, with constant arguments, so you parse no Go |
| `read` | A function from these to links, and to holes where it cannot tell |
| `Means` | When a link is really there, in your own words. A reviewer reads this |
| `sound`, `complete` | The proof that `read` reports what `Means` says, and that each one it leaves out is under a hole, also one of a relation that is not in `rels` |

`def extension : Proved` does not compile without the proofs. A proof with `sorry` or another axiom is refused. The `basis` of an answer then
has `acme, with a proof that Lean checked`. `Extension` has no proofs, and the answer says `without a proof`.

**What is refused** next to a proof, because then other code runs than the proved one: `@[implemented_by]`, `@[extern]`, `@[export]`,
`unsafe`, a `@[csimp]` theorem without a proof, a program that is not `extension.main`, and a Mitos with another text than the one that
this `mitos` was made from. So after an update of `mitos`, let the lakefile of the extension require the same version. [The check](readers/proof/Check.lean)
follows all that the program runs, up to the code of Lean and of Mitos.

**What the proof does not say:** that `Means` is what you meant, that the calls and files are right, or that Lean's compiler is
right. The lakefile is not checked further than the file that the program is made from, so it can still link other code.

## Where each fact comes from

| Fact | Read by | If it cannot be read |
|---|---|---|
| Which file imports which | Lean (`lean --deps-json`), with no build | The answer is open |
| What a build starts from | Lake's parser. A `lakefile.lean` is translated by `lake`, which runs it | The answer is open |
| When a check runs, and what it reads | `mitos.toml`, written by a person | A `lake` command of `.github/`, or a program under `.lake/build/bin/`, that the table lacks opens the answer |
| Which scripts CI runs, and which files they name | A search of each `run:` step, also of an action with `uses: ./folder`, and of the scripts that it starts or names, one after the other. What a command starts is a script, whatever its name ends in | A command whose name is in a variable, a script that the table lacks, or a text in the shell that has no end here opens the answer |
| What changed | Git | Error |
| Which Go function names, sends or serves what | Go's type checker, by [the reader for Go](readers/go/main.go) | The answer is open |
| Which Lean declaration uses which | The compiled files and the index of Lean, by [the reader for Lean](readers/lean/Main.lean) | The answer is open |
| Links of a project's own | Its extension, or `[[link]]`. A function that they name has to be one that the reader for Go has seen | The answer is open |

**Which files come first.** After a build, `checks` asks the compiled Lean files who uses the declarations that changed since the main
branch, and names those files first. A use in a proof goes no further, because what the theorem says stays the same. All of a file
counts when it was not edited yet, when a name is gone, or when the change acts without being named, such as an instance or a `simp`
theorem. This changes the order only. Every check that an import leads to stays in the answer, because a use can leave no trace.

It runs your own project's `lake` and `lean`, like any build. Run it on other people's code only where you would build that code.

## What is proved

`Mitos/` is the core. It knows links, holes and wires, and no language and no protocol.

| File | What it has | What is proved |
|---|---|---|
| [`Ledger`](Mitos/Ledger.lean) | Links, holes, who read what, and the sentence that is trusted (`Part.True`) | Nothing. This file and the next one say what an answer means |
| [`Walk`](Mitos/Walk.lean) | A question, and what it means (`Reach`) | Nothing |
| [`Accounted`](Mitos/Accounted.lean) | From sources that tell the truth to a ledger without a gap | If each source tells the truth about its part, each link of the code is there or under a hole (`Ledger.accounted`) |
| [`Reach`](Mitos/Reach.lean) | Facts about walks | `--back` is the same question from the other end (`Reach.back_iff`) |
| [`Programs`](Mitos/Programs.lean) | A walk that stays in one program until a link leaves it | It comes to all that runs from the start, if a reader told the truth about what no program has together (`Runs.reach`), and `--back` is the same question (`Runs.back`) |
| [`Graph`](Mitos/Graph.lean) | The links at each name | The index has each link of the ledger, and no other (`mem_next`) |
| [`Regions`](Mitos/Regions.lean) | Whether one of many names is in a group, without a look at each | The fast way finds what the plain one does (`anyIn_eq`) |
| [`Answer`](Mitos/Answer.lean) | The check of what the search found, and the holes that open an answer | The fast way to the holes is the plain one (`holes_eq_once`) |
| [`Find`](Mitos/Find.lean) | The search | Nothing, because no answer rests on it |
| [`Search`](Mitos/Search.lean) | Why the search always finds an answer | What it finds passes the check, for each ledger and each question (`ask_isSome`) |
| [`Sound`](Mitos/Sound.lean) | What an answer says is so | What an answer without a hole lacks, the code lacks (`true_of_given`) |
| [`Exact`](Mitos/Exact.lean) | When an answer is complete | Exactly when nothing can be missing (`complete_iff`) |
| [`Direct`](Mitos/Direct.lean) | One step, from one part of the code | An answer for a folder without a hole has each direct use of the code from there, whatever nobody read elsewhere (`steps_of_given`, and `steps_after` for two questions in a row). The fast way to its holes is the plain one (`stepHoles_eq_once`) |
| [`Missing`](Mitos/Missing.lean) | What an answer says about names that it lacks, and which of its names are sure | A name that an answer lacks lies behind a hole that it names (`behind` in `Direct`). With "none, unless …" nothing is missing as long as the printed sentences are true (`missing_unless`, `leads_unless`). A name counts as written exactly if a way of written links leads there (`strong_iff`). A link can be left out if a hole takes its place (`Part.True.drop`) |
| [`Ways`](Mitos/Ways.lean) | Ways, hops and dead ends | No known way is shorter than the one that is shown (`way_shortest`) |
| [`Verdict`](Mitos/Verdict.lean) | Rules | `[holds]` and `[BROKEN]` are true (`never_holds`, `must_broken`) |
| [`Leads`](Mitos/Leads.lean) | Whether one thing leads to another | A `no` is one in the code (`leads_no`), and each step of a `yes` is a link that a source gave (`leads_way`) |
| [`Extension/Basic`](Mitos/Extension/Basic.lean) | What an extension is | A proved one tells the truth about its part (`Proved.part_true`) |
| [`Extension`](Mitos/Extension.lean) | How `mitos` talks to the program of an extension | Nothing |

And of `mitos show`:

| File | What is proved |
|---|---|
| [`Declared`](Cli/Declared.lean) | The declaration around a line has the line, and none that has it is smaller (`around_innermost`). What is shown is exactly the lines of the file from its first to its last one (`mem_text`), and what is cut is counted (`cut_all`). Each answer has the name that was asked for (`meant_fits`), nothing is lost of several (`once_all`), and nothing is there twice (`once_apart`). That a reader gives the right first and last line is tested and not proved |

And of `mitos checks` and `mitos run`, on the functions that they run:

| File | What is proved |
|---|---|
| [`Kept`](Cli/Kept.lean) | A build is left out only if one that is run says as much (`Reply.plan_covers`). In a `COMPLETE` answer each check that a change can reach is run or has such a stand-in (`reply_all`), if the ledger has all links. Who uses what changed never takes a check away (`reply_uses`) |
| [`Built`](Cli/Built.lean) | A build has each file that one of its targets names, also through others, or the answer is open (`buildOf_roots`). Each package that is required by path is looked at (`closure_all`) |
| [`Accounted`](Cli/Accounted.lean) | What the readers found gets into the ledger, or an answer is open (`Read.accounted`). `Read.Honest` says what the readers have to get right. An import counts for each file that it can mean (`resolver_near`) |
| [`Run/Truth`](Cli/Run/Truth.lean) | `PASSED` is said only if each check that was asked for ended with 0 on exactly these files, and none of them was another one at any moment while it ran, whatever calls, edits and killed processes came before (`passed_true`). That the name of the files tells two states apart is not proved |
| [`Run/Held`](Cli/Run/Held.lean) | If two looks at the files agree, each file had the same text at every moment between them (`held_still`), and an edit that was taken back is seen (`taken_back`). The clock of the system is trusted |
| [`Sorted`](Cli/Sorted.lean), [`Table`](Cli/Table.lean) | Each command that the shell reader sees in a step or a script is understood, or it is in the list of those that are not (`sortOut_all`). One of Lake that the table lacks opens each answer (`Table.missing_all`), and one of a step that is not understood is in a row, under `ignore`, or named (`Table.others_all`). That the written lists are right is not proved |
| [`Lex`](Cli/Lex.lean) | The signs of a shell script together are its text, so none is lost, whatever the rules say (`lex_raw`) |

**The search is not trusted.** Each thing that it found has a number, its distance from the start. A small check looks at these
numbers, and the theorems are about what passes the check. If the check failed, `mitos` would stop with an error.

`Cli/` holds the readers and the printing, and what joins them to the core. All of it is tested by [`lake --dir cli test`](CliTest/Main.lean).

**To review what is claimed, read [`Cli/Claims.lean`](Cli/Claims.lean).** It has what an answer rests on (`Honest`), what is not covered, and what is proved of the functions
that each command runs, from the lines of the readers to the list that is printed:

- `ask_complete`: what an answer of `mitos ask` with `missing: none` does not list, nothing that runs comes to. What runs stays in one program until a link such as a
  call of gRPC leaves it (`Runs` in [`Programs`](Mitos/Programs.lean)). With `--in` the list is shorter, and the answer is
  still about all of it. `ask_unless` says it for `none, unless …`, if the holes with these sentences hide no link. What a library
  got is walked through and not listed.
- `ask_no`: a `no` of `ask A --to B` is one in the code, in the same sense, also for a name that a pattern fits and nobody listed.
- `uses_complete`: an answer of `mitos uses` with `missing: none` has each use from the folder, if the readers told the truth about places too. `uses_behind`: in any
  answer, a use that is not listed goes with a hole that the answer names.
- `uses_apart`: what `mitos uses` leaves out of the answer for the signature, it counts.
- `left_out_opens`: a relation that a reader can report and does not say it read opens an answer.

`mitos rules` has no such theorem. What is proved of `mitos checks` is in the table above: `Accounted`
and `Kept` together lead from what was read to what is run.

[`Cli/Proofs/`](Cli/Proofs) has the steps of the theorems in `Claims`:

- [`Found`](Cli/Proofs/Found.lean): each line that a reader prints is a fact of what it found (`parse_lines`), none is lost (`keeps`), and lines that
  tell the truth give parts that do (`part_true`). What an extension writes is read back as what it was (`lines_read_back`).
- [`Assemble`](Cli/Proofs/Assemble.lean): each link, hole and unit that a source gave is in the ledger (`kept_part`, `kept_unit`), and a relation
  that a reader can report and that all sources left out opens the answer (`left_out`).
- [`Names`](Cli/Proofs/Names.lean): both ends of each known link are among the names that a question can mean (`listed_assemble`), and if no hole is
  left, a name that nobody listed has no link (`listed_of_link`).
- [`Lead`](Cli/Proofs/Lead.lean): a `no` of `mitos ask A --to B` is one in the code, also for each name that a pattern fits and nobody listed (`decide_no`).
- [`Walk`](Cli/Proofs/Walk.lean): `mitos ask` never stops at its own check, and what an answer without a hole does not list, the code does not reach, if each
  source that the answer names tells the truth (`walk_sound`).
- [`Uses`](Cli/Proofs/Uses.lean): an answer of `mitos uses` without a hole has each direct use from the folder (`direct_all`). It rests on
  [`Homes`](Cli/Proofs/Homes.lean): no hole that can have a name of the folder is left out (`region_wide`).

One part of the reader for Lean is proved as well: a registered name acts in a file as soon as the file gets to all that the name needs (`acts_of_needs` in
[`Registered`](Cli/Registered/NeedsProofs.lean)). What a name needs, and what a file gets to at first, is read from the compiled files without a proof.

[`readers/README.md`](readers/README.md) says what a reader prints.

[`proofs/`](proofs/MitosProofs/Lts.lean) goes on with Mathlib and CSLib. A question is one of CSLib's labelled transition systems,
and what CSLib proves about those holds for answers:

- `complete_traces`: every way through the code is a way through an answer without a hole, link by link.
- `complete_stable`: a better reader, which finds more links or closes holes, never changes such an answer.

It is a package of its own, so neither an install nor an extension fetches the libraries. The proof of an extension can use
them too, if its package requires them.

## How good the gRPC reader is

The 13 repositories of `run/repos.tsv` have 565 calls on generated clients, in 6 of them. All lead to the right operation, and to
each handler that a second tool finds. That tool takes the operation from the service description and the handlers from the call
graph of `golang.org/x/tools` (VTA). Where a service is registered through an interface, the generated `Unimplemented` method is
listed too.

Reading takes 6 to 19 seconds on four cores, and 2 min 40 s for the 39 modules of Kubernetes. A question then takes under a
second, and up to 15 seconds in Kubernetes.

**An answer can be right and very wide.** In Argo CD half of the calling functions reach 130 operations, because a command there can
start the whole server in its own process. So the text shows the nearest operations with their ways. The others are counted by the
first step to them, and `--all` shows them too, as far as the answer has room. Names that need one of more than 10 that fit are a group of their own with a count. In grpc-go some of the width comes from interfaces that many types fit, such as
`error`: a call through one leads to each of them.

**A call through gRPC leads to its interceptors and stats handlers too.** Those of a server run for each operation that is registered there, so `ask Status/Check`
has the login check that is an interceptor. Those of a client are behind the generated method that sends. Which of two servers an interceptor is for is
not followed: both count if some package, such as a `main`, has the option and the service. An interceptor that only calls the handler leads to no handler of another operation. A
question about the interceptor itself has them all.

**What only an interceptor that keeps its handler leads to is counted apart.** An interceptor of a gRPC server gets the handler of each call. Which services are on
that server is not read, so in an answer it leads to the handlers of all services, and with them so does all code that starts a server. The answer
says how many operations have no other way, as in `644 operations of these only through an interceptor of gRPC, …`, and the JSON has them under
`apart`. They stay in the list: some of them can be real, namely those of the services on that server. A `yes` of `--to` says
so if its way goes through one, and a rule does not say it.

**So is what only code for tests leads to.** A mock in a file without `_test` is read like all other code, and product code leads to it through the
interface. `23 operations of these only through code that nothing but a test of this repository imports` counts those with no other way. It is decided
from each `import` that is written in the repository, in every module and for every system. Nothing is left out, because a program elsewhere can import
such a package, as with a driver for a library. In a module that no program of the repository imports, nothing is counted apart.

Both are in the group `wide` of an answer.

**A question stays in one program.** Two programs with a `main` of their own never call each other, also if both use one list in a shared package. Go puts a package into
a program only if its `main` imports it, also through others. So from `cmd/p.main` a way leads only into such packages, and from any other name it does not lead
into the `main` of a program that lacks the package of this name. `--back` leaves out the same. A call of gRPC leaves the program, and so does a link of
a relation of your own: behind it, everything counts again. Nothing is left out for a name with a `*`, for a program with an import that is not found, and if `mitos.toml` or an
extension has links of `uses`, `can-be` or `takes`. If a program can load plugins of Go, it has the plugins of this repository too: each package `main` whose
`main` is empty or not there. What a plugin from elsewhere brings is not read.

**A test stays in its file.** Vitest and Jest give each file of tests its own modules and its own `globalThis`, so what one test puts into a shared list, no other
test finds there. A question about a name in such a file, `x.test.ts` or `x.spec.ts`, leaves out the other ones, and `--back` does the same. A name in any other
file still reaches all tests, and they reach it, also a setup file. This rests on how the two runners work and not on the code. So
nothing is left out if a file can share its modules, or if Mitos cannot tell:

- a config sets `isolate`, `singleWorker` or `runner` to anything but `true`, a script has one of the first two, or a config imports a file that is not there or a package of the repository;
- a test loads code that loads a module whose name is computed;
- for one file: another file has its name in quotes, it imports another runner such as `bun:test`, or the project has Mocha, Jasmine, Karma or Cypress;
- for the files that a script gives to another runner, such as `bun test on-bun`. If the script names none, that is the folder of its `package.json`.

**A function that is kept somewhere and called there is followed.** A field (`backend.backend.fsyncDir`), a variable of a package and a
parameter (`cli.RetryUntilSucceed(action)`) have a name in the answer, and `can-be` leads from it to each function that is put there
anywhere in the repository. A function without a name has the name of the one around it with a number: `New.func1`. The values of one
field are one set, whatever the struct and the order. So an answer can name a function that is never there at that moment.

**A function that is handed over belongs to who hands it over.** With `func run(f func()) { f() }`, `func A() { run(x) }` and
`func B() { run(y) }`, `A` leads to `x` and not to `y`. `ask run` shows both, by `run(f)`, and so does `ask run --to y`.
`ask y --back` lists `B`, `run(f)` and `run`, and stops there. Nothing is lost by that: a caller that hands `y` over has a link to `y` itself,
or to the field, the variable or the result that has it, so it is in the list without the way through `run`. This holds only
if `run` calls `f` before it is left behind: a call, `defer`, `go`, or another function that does the same with it. It can also call `f` in a
function without a name that stays inside: `run` calls that one, gives it to `sync` or `errgroup`, as in `g.Go(func() error { return f() })`, or hands it to
another function of yours that only calls it. A question about that other function shows `x` and `y` too.
If `run` keeps `f` or such a function in a field, a variable of a package or a channel of another function, returns it, changes `f` or gives it to
another library, or if `run` is a value itself, then each caller of `run` leads to what all of them hand over, as before.

**The body of a loop over a function is a function without a name.** With `for range all { x() }` the function `all` calls the body, and so the holder
hands it over: `all` leads to `x`, and not to what the holder does after the loop. The number of such a body comes after those of the functions
without a name around it. An iterator that is given back or kept in a field, as `slices.Values(s)` is in code of your own, is such a function too, so each loop over it has only its own
body. If a function with a name is kept as a value, each loop over it leads to the bodies of all loops over it.

| Where a function goes | What the answer has |
|---|---|
| A local variable, a result, a slice, a map, a channel, a pointer, a struct, generic code | What is put there |
| An interface value: `x.(func())` | Each function of that type that becomes an interface value: `any.(func())` |
| Code outside of the repository, and back: `atomic.Pointer`, a field of `http.Server` | Each function of that type that the same module, or package of Go, was given: `given/net/http.(func(net.Conn, net/http.ConnState))` |
| A function of your own whose calls an extension reads | Nothing more than the caller. The extension says where it goes, as with a handler of a topic |
| `reflect.Value.Call`, or a pointer from `unsafe` | The answer is open. `--back` is open too, but not for a function that is only ever called by its name |

It was compared with VTA on the server, etcdctl and the test tools of etcd and on Argo CD: 4,300 pairs of a caller and a function
that it calls through a value. The links lack 190 of them. There VTA takes all slices, or all results, of one type for one, and the
code puts the function somewhere else. No question about 99 operations became open. Half of them reach at least 1.3 times as much as
before in etcd, and 1.4 times in Argo CD. The widest reach 3,123 and 6,478 names.

If a package does not compile, a function that it keeps in a field of another package can be missing. Then each place that it can fill
has a hole, and each function that calls what is there.

**A method that only a library calls is followed from the code that gives the value away.** `http.ListenAndServe("", h)` leads to
`ServeHTTP`, `sort.Sort(l)` to `Less`, and `fmt.Sprint(e)` to `Error`. Which methods count depends on what the library asks for:

| The library gets it as | Methods that count |
|---|---|
| An interface | Those of the interface, and of other interfaces that the type fits and that the same module declares, such as `http.Flusher`, or asks for in its code. `http.ResponseController` asks for `interface{ FlushError() error }` |
| `any` | Those of `error` and of the interfaces of `fmt`, `encoding`, `encoding/json`, `encoding/xml`, `encoding/gob`, `database/sql` and `log/slog`, also of its exported fields, and those that the module that gets it declares or asks for |

A value that is an interface already can be asked for more: `errors.Is(err, …)` leads to the `Is` and `Unwrap` of each error of the repository.

In a generic function the types come from who calls it: with `func show[V any](v V) { fmt.Sprint(v) }`, `show(T{})` leads to `T.String`, and another caller does
not. A question about `show` itself has all of them. For the elements of a list or a map, methods with a pointer count too, since `json.Unmarshal` makes them.

With every interface of every library, half of the operations of Argo CD reached 3,684 names or more. With this choice it is 1,026, and 730 with none.

**Not seen, and the answer does not say so:**

- When a library calls what it was given. `mux.HandleFunc("/", f)` leads to `f` from the function that has this line, and not from the
  one that starts the server. A few packages of Go are followed further: who logs with `log/slog` leads to the handlers, who parses flags to `Set` of
  the values, who sends with an `http.Client` to the transports, and who opens a database to the drivers.
- A library that gets a value and hands it on to another library, which asks for an interface that is not in the table.
- What the protobuf library does with a message: methods in files that `protoc` made, and calls from there.
- The inside of dependencies, tests, and code for another system than the one it runs on.

## Report a wrong answer without showing your code

```bash
mitos trial                  # how to make a small made-up project that gives the same wrong answer
mitos trial check my-case    # look for words that are not public, and show the commands. It runs nothing
mitos trial check my-case --run    # run it, and print the text to share
```

A made-up name is one letter, or one letter and one digit. `check` refuses every other word that is not on
[a public list](Cli/Case/Words.lean): the languages, a few tools, `mitos`, and the standard packages of Go that the case imports. That goes for
paths, texts and comments too, and [it is proved](Cli/Proofs/CaseWords.lean) that no other word gets through. It runs exactly the text that it prints, in a new
folder. Nothing is sent.

It is a check against accidents. Somebody can still hide a message in the order of public words, and the shape of the code says a little. So read the text first.
In place of a folder it takes a file with such a text, as from an issue. `--run` has no sandbox, so read the commands of somebody else first.

## What it does not do

- Follow a folder or a pattern that a script names, such as `cases/*`. A whole path is followed. One in a Markdown file is
  shown apart, since no check follows from it.
- Draft a check that is no command of Lake and no script, such as `lake env lean a.lean` or a `grep` in a workflow. It does not name
  them either, so compare the draft with the workflows. Variables that a step sets with `env:` are not in the draft.
- Say that something is broken. It says what can be.
- Read a script in another language than the shell. It is searched for paths, and one that starts Lake opens the answer.
