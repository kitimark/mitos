# mitos

`mitos` reads code by its names, follows who uses what, and says when a link may be missing. It knows Lean, Go, TypeScript and JavaScript, C and C++, calls of
gRPC, and HTTP from a page to its server.

This is an experiment. Names, files and answers change without notice.

## Which command

| You have | Type |
|---|---|
| A name, and want its code | `mitos show Server.Get Config.load`, several in one call |
| Only a file | `mitos outline app/server.go` |
| Lines of `rg`, also of a message that is printed | `rg -n word \| mitos at`, then `mitos ask Name --back` |
| The question how something works | Its README and its files first. `mitos` only for a name in them |
| A name to change | `mitos uses Server.Get`, with `--signature` if its type changes |
| The question what leads where | `mitos ask Server.Get`, `--back` for what leads to it, `--to B` for whether it leads to B |
| A change | `mitos impact`: declarations, theorems, tests and checks that it touches |
| A change in Lean | `mitos checks`, then `mitos run`, which runs them |
| A folder to clean up | `mitos unused app`. It is no proof |

If the tests start the program, as those of `cli/` do, `impact` names every suite. Then it is good for the theorems and checks of a change. Its short list of tests that call the change is not
enough to skip another one.

`mitos <command> --help` has the options. `show`, `outline` and `at` only parse, so they need no build and read a file that does not compile.

```bash
curl -fsSL https://raw.githubusercontent.com/kitimark/mitos/main/cli/get.sh | bash   # a download, into ~/.local/bin
cd <your project>
mitos uses Server.Get     # works at once. `mitos setup` writes a mitos.toml, and installs three skills for agents. `--agents` also tells them in CLAUDE.md
mitos doctor              # what it cannot read here, and which program it misses
```

The download is for Linux (x64, arm64) and macOS (arm64). `cli/install.sh` builds it from a checkout. A question needs the tool of its language: Go, Node with npm, the Lean of the project,
or Clang. Without one, only that language has no answer. A Lean project has to be built before `uses` and `ask`. A reader is built once on your machine, and what it found is kept under
`.mitos`, so the first question is slow and the next ones are not.

## The names

A name is the folder, the type and the function: `server/app.Server.Get`. In TypeScript the file stands for the folder: `web/src/orders.Page.submit`. In Lean it is the name of Lean. **The
end of a name is enough.** What you copy also works: `(*Server).Get`, `Server#Get`, `a.ts:submit`, an import path of Go, `a.go:120`, and each line that an answer prints.

An operation of gRPC is `shop.Orders/Get`, and one of HTTP `GET /api/users/{}`. `{}` is one part that only a run knows, `{**}` one or more. A question can have `/api/users/5` too.

A function of a library can be asked for too: `ask fmt.Println --back` and `uses fmt.Println` say who calls it. No other answer lists one, and what it runs is not read.

A name of two or three things is answered for each. Of more the answer is a list. A name that is not there gets the nearest ones.

## What an answer says

```text
v3.raftLog.maybeCommit (log.go:455), who uses it: 1 user, and 6 in tests
missing: none
  written
    v3.raft.maybeCommit  raft.go:778   return r.raftLog.maybeCommit(entryID{term: r.Term, index: r.trk.Committed()})
  in tests
    v3.TestCompactionSideEffects  log_test.go:337   require.True(t, raftLog.maybeCommit(raftLog.lastEntryID()))
    …
    … and 1 more in log_test.go:715
```

**`missing` says if a name can be lacking.**

| The line | Do this |
|---|---|
| `none` | Nothing. A search for the word adds nothing |
| `none in the code that was read`, and `unless …` | Check each sentence once. They are about code outside of the project, or a library |
| `none that TypeScript resolves` | Each resolved use is there. Look at a place after `?` if it says your name: a type such as `any` can hide a use |
| `can be` | Read the first place after `?`, and the lines under `Found as text` |

**`wrong` says how many names are less sure.** They stand in groups: `written` is in the code at that line, `fits` comes through an interface or a stored function, and `wide` is one of many that
fit. What the code comes to only if a library runs what it was given has one line after the groups, with a count, and `--all` lists it. If mitos has a rule for the library, as for `sort.Slice`,
it is code like any other. Also a `written` step can never happen in a run, since nobody checks the conditions on the way.

**Two callers of one interface.** `a(x)` and `b(y)` each hand a function to the same method of an interface, or to the same function of a library that can keep it, such as `Go` of an `errgroup`.
What code outside does with them, nobody knows: it can keep `y` and run it when `a` calls. So the answer about `a` has both, and says of both that they only can be there: under `fits`, or in the line about what
only a library leads to. Where the code of the function was read and only calls what it gets, `a` leads to `x` and not to `y`.

**A function that is a value.** `uses f` names who writes `f`. If `f` stands in a list or is a result, somebody can call it there without its name. Then a line says where it is a value, and
`uses f --signature` has those who call it.

`not known` is no "no". What only goes over HTTP stands apart, under `over HTTP`. `ask` and `uses` end with 0 for each answer and with 1 on an error, and `-o name` and `-o line` with 3 if something
can be missing. `--json` has more, and with `--all` each step. An answer of `checks` begins with `COMPLETE` or `OPEN`.

## How it works

```text
 your code ─▶ reader ─▶ IR ─▶ solver ─▶ check ─▶ links and holes ─▶ walk ─▶ check ─▶ answer
             (one for       (one small           ▲
              each           language)     rules: what a library
              language)                    or a protocol does
```

1. **A reader** asks the compiler of one language and translates what it says. It follows no value and knows no library. What it cannot say is a gap with a place and a reason, and never silence.
   [`readers/`](readers) has them.
2. **The IR** is one small language in Lean for what runs: a value goes from here to there, a function is called, a field is filled. [`Ir/README.md`](Ir/README.md) explains it. Who names what,
   such as a type in a signature or a lemma in a proof, stands beside it.
3. **The rules** say once, for all projects, what a library does: that `sync.Once.Do` runs its argument, or that `app.get("/a", f)` serves a route. [`Ir/Rows/`](Ir/Rows/README.md) has them. A call of
   a library without a rule stays open.
4. **The answer.** A search finds which value gets where, and which names a question comes to. The search is not trusted: a small check looks at what it found. `Cli/` prints it.

### Where each fact comes from

| Fact | Read from | If it cannot be read |
|---|---|---|
| Go | Its type checker, by [`readers/go`](readers/go) | A hole, with the reason |
| TypeScript, JavaScript | Its type checker, by [`readers/ts`](readers/ts) | The same |
| Lean | The compiled files and Lean's index, by [`readers/lean`](readers/lean) | The same, for each file that is not built as the source is now |
| C, C++ | Clang, by [`readers/c`](readers/c) | The same |
| Where a declaration begins and ends | A parser for each language, and the text for Lean. A guess has a `?` | The answer says so |
| Which Lean file imports which, and what a build starts from | `lean --deps-json` and Lake | `checks` says `OPEN` |
| Which checks there are | `mitos.toml`, which a person wrote, and the scripts of CI | The same |

It runs the `lake`, `lean` and `go` of your project, like any build. So run it only on code that you would build.

## What is proved

**If `missing: none` stands in an answer, nothing is missing, as long as the readers and the rules are right, and but for the gaps that stand under "Not proved".**

- **Proved**, with each step checked by a computer: if your code can get from `a` to `b`, then `ask a` lists `b`, or the answer says that something can be missing, and why. `ask b --back` lists `a` in
  the same way. Once the links of your code are known, `uses` and a `no` of `--to` are right too.
- **Only tested:** that a reader sees all that your code does, and that the rules about languages and libraries are right. More than a thousand small programs try that, and most of them really run
  ([`eval/coverage`](../eval/coverage/README.md)). This is where a wrong answer most likely comes from.
- **Not proved:** the way of a function that is handed on through several others, and for `--back` also where an open place can lead. That the program does with files and with the printed text what it
  should. And `impact`, `unused` and `rules`.
- **Taken for granted:** a value gets from Go, C or Lean to TypeScript only over HTTP, gRPC or a `[[link]]` that you write. Lean can take some names without a trace, and the answer says so then.

For who wants to check it, here are the theorems. [`Cli/Claims.lean`](Cli/Claims.lean) begins with what every answer rests on, [`Ir/Whole.lean`](Ir/Whole.lean) says the same of the way from the
readers to the answer, and [`proofs/`](proofs) goes on with Mathlib and CSLib.

| Part | The theorem | It says |
|---|---|---|
| The IR | [`only_found`, `really_found`](Ir/Only.lean) | Each value that can get to a place is in the answer that the check accepts. This is about all units that were read. Everything that was not read is "outside", and that can run only what gets there |
| From the IR to links | [`facts_way`, `facts_open`](Ir/FactsFound.lean) | A way in the IR is a link, and an open place in it is a hole |
| From the IR to `ask` | [`whole`, `whole_back`](Ir/Whole.lean) | What a run leads to is listed, or the answer says why something can be missing. The same for `--back` |
| Units in bytes | [`say_back`](Ir/Basic.lean) | What is written is read back as the same |
| The walk | [`ask_complete`, `ask_no`](Cli/Claims.lean) | What `ask` does not list, the code does not reach. A `no` of `--to` is one |
| One step | [`uses_complete`, `uses_behind`](Cli/Claims.lean) | `uses` has each use. In an open answer, a use that is lacking lies behind a hole that is named |
| Routes | [`Cli/Proofs/Route.lean`](Cli/Proofs/Route.lean) | A route is left out exactly if it takes no request that the page can send |
| `checks` and `run` | [`Cli/Kept.lean`](Cli/Kept.lean), [`Cli/Run/Truth.lean`](Cli/Run/Truth.lean) | A check is left out only for one that does as much. `PASSED` is said only of exactly these files |
| `show` | [`Cli/Declared.lean`](Cli/Declared.lean), [`Cli/Commands/Show/Window.lean`](Cli/Commands/Show/Window.lean) | What is shown is exactly the lines of the file, and what is cut is counted |

## What it does not see

- A name that only a run makes, such as `require(x)`, a name in a text that is run, or reflection, is open and not followed.
- What goes through a queue, a log or a database. A `[[link]]` adds it.
- A server or a client of a library without a rule. The answer says that it serves something, but no route of hono, koa or Nest is known.
- Scripts and pages in languages without a reader. If one has the word and you ask about its folder, it opens the answer.
- Which `main` a test starts as a program. `impact` lists such tests as not known, and a `[[link]]` says it.
- A walk with `ask` through a large project in TypeScript can take minutes.

## mitos.toml

It is not needed for a question. A project writes one for its checks, its rules, and for links that no reader can see:

```toml
use = ["lean", "grpc"]     # grpc is Go, TypeScript and C, with gRPC and HTTP

[[check]]                  # for `mitos checks`
run = "lake --dir cli test"
when = "every pull request that changes cli"

[[link]]                   # the program that a test starts
rel = "computes"
from = "CliTest.Project.run"
to = "cli/Main.lean/main"
at = "cli/CliTest/Kit.lean"

[[rule]]                   # for `mitos rules`
says = "a refund never charges"
from = "web.Refund"
never = ["Service.Charge"]
```

`mitos setup` drafts the checks from CI. An answer stays `OPEN` until a person has read the draft and deleted `draft = true`. [The skill](skills/mitos-setup/SKILL.md) explains each key, and
[`wiring/`](wiring) has the rows behind `use`.

`mitos run` shows one line for a pass, and for a failure the first errors. It goes on if the call ends, and the same command waits for the rest. What passed on exactly these files is not run
again. `mitos run --before '<command>'` says whether it also fails without your change.

## Write an extension in Lean

For a private library, another language or a format of your own. It is a Lake package with a program `extension`, and `extensions = ["tools/acme"]` in `mitos.toml` turns it on.
[`examples/acme`](examples/acme) is a whole one, and [`readers/README.md`](readers/README.md) has what it prints.

| You write | What it is |
|---|---|
| `files`, `calls` | What you want to read: files by a pattern, and calls of functions by name |
| `read` | A function from these to links, and to holes where it cannot tell |
| `Means` | When a link is really there, in your own words. A reviewer reads this |
| `sound`, `complete` | The proof that `read` reports what `Means` says, and that what it leaves out is under a hole |

`def extension : Proved` does not compile without the proofs, and `sorry`, another axiom or code that replaces the proved one is refused. `Extension` has no proofs, and each answer says so. That
`Means` is what you meant, nobody can check but you.

## Report a wrong answer without your code

`mitos trial` says how to make a small made-up project with the same wrong answer. `mitos trial check my-case` refuses each word that is not on [a public list](Cli/Case/Words.lean), and with `--run`
it prints the text to share. It sends nothing. Read the text before you share it.
