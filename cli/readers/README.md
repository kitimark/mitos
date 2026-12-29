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

## Relations of `grpc`

| `rel` | From | To | Example in Go |
|---|---|---|---|
| `uses` | code | code | a body calls, stores or passes the function |
| `can-be` | code | code | a method of an interface can be the method of this type |
| `sends` | code | operation | the client method that calls it |
| `serves` | code | operation | the method that a server registers for it |
