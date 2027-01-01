# Rows: what a library does

A reader knows no library. A call of one is a call of a name with its import path, `(*sync.Once).Do` or `library js.Array.push`, and a **row** here says what it does, once
for all projects. `Unit.withRows` puts the steps of the row in place of each call, with places of its own for each call, so what two calls of `new Map()` make are two objects.

| File | What is in it |
|---|---|
| `Basic.lean` | The language of rows, and `Promise.withRows`: the rows keep what a reader promises, so `found` holds with them |
| `Script.lean`, `ScriptNet.lean` | JavaScript: the language and Node; then clients and servers of HTTP (express, fastify, hono), protobuf-ts, Connect |
| `Go.lean`, `GoNet.lean` | Go: the library and hclog; then `net/http`, chi, gorilla, gin, echo, grpc-go, connect-go |
| `C.lean` | C: what runs a function that it gets, and the list of what does not. Of C++ only the streams: the rest is in headers, and the reader has their steps |
| `All.lean` | Which row a name has, and the methods of a library that a value of an interface has |
| `Http.lean`, `Named.lean` | The name of an HTTP operation from the known pieces of an address. `sends_named`: each request that the program can make is taken by an operation that `Web.sends` gives, or the call is open. Not covered: a client with a base, and servers |
| `Texts.lean` | The texts at a place by the exact rule. A search finds them, and a check says that none is missing (`words_found`). If it does not, no text is known |
| `Protocol.lean`, `Operations.lean` | What the facts of a protocol mean, and who sends and serves. The bridge asks `Operations.lean` |
| `Ways.lean` | One request or one route at a time. A helper `add(path, handler)` is followed to each of its calls, and a table to each of its rows, so a path gets only its own handler. What a helper sends for its callers is at `get(…)`. No theorem is about this: it leaves something out only where every way into a parameter is one of the calls that it follows |
| `Format.lean` | The texts of `fmt.Sprintf` and `path.Join`, and the texts that `json.Unmarshal` puts into a struct |
| `Whole.lean` | No name has two rows, and the rows keep to the words of the protocols |

## How to write one

A row is a list of `Do`. `.arg 0` is the receiver, or `this`. A place `.its "x"` belongs to this call, and a path that begins with a space is the library's own.

```lean
row "Once.Do"   [run (a 1)]                                     -- it calls its argument
row "Map.set"   (entry (a 0) (a 1) (a 2) (value (a 1)) ++ …)    -- it stores by the key, if the key is a constant text
row "WeakRef"   (born "ref" ++ [to self " value" (a 1)])        -- a constructor, also below a class of the project
```

- **A row says everything, or it says `more := true`.** Then the call stays, and the library can do what it likes with what it got.
- A result that the row does not write is what its type says, or a value of the library.
- `Made` is a function that the library makes and hands out, such as `resolve` of a promise or `cancel` of a context.
- `tell` is a fact of a protocol: `sends HTTP`, `serves HTTP`, `sends gRPC`, `serves gRPC`, `serves one gRPC`. `GoNet.lean` has their arguments.
- `Inside.lean` finds the handler inside its middleware, `m.Handle("/a", wrap(newPage(s)))`: it follows the value at the route into the calls that made it. If a part of that is
  not known, the route keeps what the whole program says. What runs before the handler has the relation `runs first`, from the operation. Middleware that is known to hand on to this
  handler only has `goes through`, and no walk goes on from there, since it stands around other handlers too. What it runs besides has links from the operation.
- **A package asked about itself** has its own code and no row in its place. Only the rows of a package that serves or sends stand next to its code, since no code says which operation a route is.
- Middleware with a path, `app.use("/admin/*", login)`, tells `can serve HTTP`: it is an operation if the project wrote it, and routes that its path never meets leave it out.
- A call into a library that can get to gRPC and is not read is an open place for the operations, unless `Go.known` lists its package. The reader for Go finds these functions by name
  (`readers/go/speaks.go`), so some of them may send nothing.
- `since` and `before` are versions. No row has one today, since the major version is in the import path. Nothing reads them before a reader gives the version of a package.

**A person reads each row, and a program shows it.** `programs/` has one small function for each, which really runs:

```bash
python3 cli/Ir/Rows/programs/check.py <mitos-ir> <reader of js> <reader of go> <reader of c>     # ends with 1 if something ran and the rows do not say so
python3 cli/Ir/Rows/programs/web.py <mitos-rows> <reader of js> <reader of go>                   # real servers and clients. web-js needs `npm install` in it
mitos-rows used <readers> <folders>                                                              # how many calls each row has. Write a program for the largest first
mitos-rows unused <readers> <folders>                                                            # the rows that no program calls
```

`CliTest/testdata/pages` and `CliTest/testdata/shapes` make programs by chance and run them (suites `Pages` and `Routes`). `mitos-rows facts go|ts <folder>` prints what they compare with.

## Which row is missing

`mitos-rows missing <reader> <folder>` goes back from each open call of a project to the functions of libraries that it comes from, and counts them. The first line is the next row to write.

## What the rows cannot say

- **Who calls a closure.** A value has no caller. A handler behind middleware is followed if each function on the way is made at the route (`Inside.lean`), and a plain helper too (`Ways.lean`).
  Middleware that has the next handler in a field of a struct, or that runs it in one more closure, still leads to the handler of each route that it stands around.
- **What comes first.** A variable that is set twice has both values, so a request can be said to go to an address that was overwritten.
- **That two conditions belong together**, as for a method and an address that depend on the same one.
- A store into an object that nobody knows.
- An address with `.`, `..`, or with a value next to a text in one part of the path. It has no name, and that place is open.
