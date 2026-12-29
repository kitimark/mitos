# What a reader prints

A reader is a program that turns code into links for `mitos ask`. Mitos runs it with the root of the repository, and
reads one JSON object per line from its output. The core knows no language: a new language is a new reader.

Every line has `unit`, the thing that was read as one, such as one Go module, except a group.

| Line | Fields | It says |
|---|---|---|
| Link | `rel`, `from`, `to`, `at` | `from` does `rel` to `to`, seen at `file:line` |
| Name | `rel`, `name`, and if known `in` (its file) | this name was read, also if it has no link |
| Hole | `rel`, `hole` (why, in words), and the ends below | links can be missing here |
| Read | `rel`, `"read": true`, and if useful `reader` | "in this unit, each link of `rel` is above or under one of my holes" |
| Group | `group` (its name), and who is in it, below | a set of names, for holes |

Without the line `read`, a relation counts as not read in that unit, and that opens the answer.

## Where a hole is

A missing link goes from one set of names to another. The less a hole covers, the fewer answers it opens.

| The end `from` | The end `to` | Set |
|---|---|---|
| `from` | `to` | one name |
| `from-among` | `among` | one group |
| neither | neither | every name |

    {"group": "package e2e/runner", "under": ["e2e/runner"]}
    {"group": "e2e/runner can use", "under": ["e2e/runner", "api/client"]}
    {"unit": "Go module e2e", "rel": "uses", "from-among": "package e2e/runner", "among": "e2e/runner can use",
     "hole": "e2e/runner does not compile: undefined: x"}

(One line each in the output.)

A group says who is in it in one or more of these ways. A name has to pass all that are there:

| Field | A name is in the group if |
|---|---|
| `under` | it starts with one of these folders and then `.` or `/`. An empty folder, `.` or one with a `/` at its end is an error |
| `in` | its file is one of these |
| `words` | its last part is one of these |
| `registered` | it was listed with `"registered": true`. With `words`, one of the two is enough |
| `of` | it is in this other group too |

**If you are not sure, say more and not less.** A name that a group may have has to be in it. A name whose file nobody
listed counts as in every group that asks for a file. A hole that is too wide costs an answer. One that is too narrow
makes an answer wrong.

## Names

- A name of the repository's own code is the folder from the root, then the type and the function: `server/app.Server.Get`.
- Code from outside has its import path in place of the folder.
- A gRPC operation is `package.Service/Method`, as in the `.proto` file, in every language. This is how a client in one
  language meets a server in another one.

- A function without a name belongs to the named one around it. Two things that would get one name are told apart by their
  place, such as `server/app.box@server/app/box.go:12.Get` for a type inside of a function.

A line of a name can also say `"registered": true`, if code can use the name without writing it, and where its text is:
`file`, `first` and `last` (lines), and `of`, the hash of the text that was read. Only the reader for Lean does this today.

## Relations

A project follows a relation with a `[[wire]]`. The two files in [`wiring/`](../wiring) follow these:

| `rel` | From | To | In Go (`grpc.toml`) | In Lean (`lean.toml`) |
|---|---|---|---|---|
| `uses` | code | code | a body calls, stores or passes the function | in four parts, below |
| `can-be` | code | code | a method of an interface can be the method of this type | not needed, below |
| `sends` | code | operation | the client method that calls it | – |
| `serves` | code | operation | the method that a server registers for it | – |
| `states` | – | – | – | `theorem small : two < 3` states `two`: its type has it |
| `computes` | – | – | – | `def big := two * 2` computes with `two`: its value has it |
| `proves` | – | – | – | a proof that needs `two`, also if only a tactic took it |
| `names` | – | – | – | the source writes `two`, and the compiled file does not keep it |

- **`uses`** says that one names the other. It does not say that a call happens. A function that is stored here and called
  there is found here. Lean splits it, because a change to a proof goes no further than the proof.
- **`can-be`** goes from what the caller sees to what can run. It is needed where a call names only the interface: `s.Area()` in
  Go names `Shape.Area`, and `Square.Area` runs. Give a link for each type that fits, also if nobody passes it. In Lean the
  call itself has the instance as an argument, so `computes` leads to it. An instance `states` its class.
- **`sends` and `serves`** both point at the operation, so that neither side has to know the other. Give the function that
  has the name of the operation in its hand. `uses` leads from there to its callers.

## When a hole is needed

Print one for each place where a link can be that you did not print. These are the usual ones:

| What the reader meets | In Go | In Lean |
|---|---|---|
| Code that does not compile, or is not built | a hole in each relation, for the whole module | a hole from the file, to what its text names |
| A name that is computed at run time | `Invoke(ctx, "/a.B/" + name, …)`: a hole in `sends` from this function | `#eval` that makes a name from a text: a hole from the file |
| A value whose type is not known | a server that is registered through a stored function: a hole in `serves` to its operations | – |
| Something that leaves no trace | – | a `simp` theorem that holds by `rfl` |
| A tool, a file or a library that is missing | end with an error. Mitos makes it a hole in each relation | the same |

A place that you know of and cannot make a hole of is a limit. Write it where a user reads it, since the answer will not say
it. Today these are: in Go, a method that is called by a name through `reflect`, tests, and code for another system. In Lean,
a changed option in a lakefile, and a name that a tactic puts together from parts of words.

## The calls that an extension wants

Mitos passes names after the root, such as `bus.Client.Publish`. For each call of a function whose name is one of them or ends
with one after a `.` or a `/`, print one line, so that an extension parses no source of that language:

    {"unit": "Go module .", "call": true, "from": "web.Buy", "to": "bus.Client.Publish", "path": "web/web.go", "line": 9,
     "args": [{"text": "order.paid"}, {"name": "web.handle"}, {}]}

`text` is a constant text, `name` is a function or a variable of a package, and `{}` is anything else. A function that is named and
not called has no `args`. A reader without such calls ignores these names, as the one for Lean does.

## How Mitos runs a reader

An entry in `readers` of [`Cli/Reader.lean`](../Cli/Reader.lean) has the file that turns the reader on, its sources, the command
that builds it, and commands whose output changes when the result can. It is built once for a user, in `~/.cache/mitos`. Its output
is kept under `.git` for exactly the files that it read. A reader changes nothing in the project. It exits with an error if it could
not read, and never with half of an output.

## The test that every reader passes

    lake --dir cli test -- Contract

[The suite](../CliTest/Suite/Contract.lean) has one small project for each language, and asks `mitos` the same five things: a use,
an implementation, a name that is computed, a file that does not compile, and an edit after the first run. It also runs each reader
once more without its holes, and that has to fail. A new reader adds one `Sample`. A reader without a sample is an error.

## Two decisions

**`mitos checks` does not take the readers for a build tool other than Lake.** `checks` asks which files a build compiles again. These
readers say who uses what, and a use can leave no trace, so an answer from them could leave out a check that fails. This is why
`checks` takes its order from the reader for Lean and not its list. Another build tool needs links of its own, `imports` from
file to file and `builds` from check to file. They can have the lines of this page. Nobody has asked for one yet, so none is there.

**A project cannot add a reader in another language than Lean.** Its own reader is an [extension](../README.md#write-an-extension-in-lean):
Mitos gives it the files and the resolved calls, and Lean can check a proof that it hides nothing. A foreign program would need its own
build, its own rule for when its output is old, and nobody would run the test above on it. The price is that a project with a language
that Mitos lacks reads it as text, or adds the reader here, with a sample. If a project comes that can do neither, one key in
`mitos.toml` can add it, and nothing here has to change for that.
