# What a reader prints

A reader is a program that turns code into links for `mitos ask`. Mitos runs it with the root of the repository, and
reads one JSON object per line from its output. The core knows no language: a new language is a new reader.

Every line has `unit`, the thing that was read as one, such as one Go module, except `apart`, `unless`, `resolves`, `program` and `alone`, and a group can leave it out.

| Line | Fields | It says |
|---|---|---|
| Link | `rel`, `from`, `to`, `at` | `from` does `rel` to `to`, seen at `file:line`, or at each of `file:3,8` |
| Name | `rel`, `name`, and if known `in` (its file), and `note` (one line) | this name was read, also if it has no link. A complete answer about who uses it shows the note |
| Hole | `rel`, `hole` (why, in words), and the ends below | links can be missing here |
| Read | `rel`, `"read": true`, and if useful `reader` | "in this unit, each link of `rel` is above or under one of my holes" |
| Group | `group` (its name), and who is in it, below | a set of names, for holes |
| Files | `files` | these files were read whole, also if no line comes from them. What is not known of one is a hole |
| Apart | `apart` (why, in words), and `names` | a way through one of these names says little, because something general leads to all of them. An answer says how many operations have no other way. It lists them all the same |
| Sentence | `unless` (one line, in words), `holes` (reasons, as the holes have them), and if so `"direct": true` and `"only": true` | no link is missing at the holes with these reasons, unless this is true. An answer says "none, unless …" in place of a list of places. It stays open, and nothing else of it changes. Of two sentences for one reason the first counts. With `direct` only a question about who uses a thing directly has it, and with `only` a walk too, [below](#what-a-type-checker-does-not-resolve) |
| Resolver | `resolves` (who) | an answer about who uses a name of this reader says no more than what this resolved, [below](#what-a-type-checker-does-not-resolve) |
| Program | `program` (a package, as the start of its names), `rels`, and `without` (packages) | no program has code of this package and of one of `without`, and a link of `rels` never leads from one program to another. An answer leaves out what cannot be in one program with its start |
| Files that run alone | `alone` (files) and `rels` | no program has code of two of these files, such as two files of tests that Vitest gives a process each. An answer for a name of one leaves out the others |
| Call | `"call": true`, `from`, `to`, `args`, `path`, `line` | an extension asked for the calls of `to`, and this is one |
| Asked | `asked`, and `path`, `ends`, `name` or `run`, and if a unit rests on it `unit` | the reader asked the disk this, [below](#what-a-reader-asks-the-disk) |
| Lost call | `"call": true`, `hole` (why), and `to`, as the extension asked for it | a call of `to` can be missing here |

A lost call opens each relation of the extensions that asked for `to`, at both ends. Only the extension knows which names it
makes of a call, and it cannot know of a call that it was not given.

The program is strict, since a line that it does not understand could be a lost link. These are errors: a link or a hole in a relation
without its `read` line for that unit, a group that is described twice, and `of` with a group that no line before it describes.

Without the line `read`, a relation counts as not read in that unit, and that opens the answer. So does a unit for which the reader asked for no file:
give the question `file` its `unit` for each file that was really read, and for the settings of a unit without files.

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
| `under` | it starts with one of these folders and then `.` or `/`. An empty folder, `.` or one with a `/` at its end is an error. An operation of HTTP is under its method with a space, `GET ` |
| `in` | its file is one of these |
| `words` | its last part is one of these. An empty list has nobody |
| `registered` | it was listed with `"registered": true`. With `words` or `names`, one of them is enough |
| `names` | it is one of these. A name whose file nobody listed counts too |
| `loosely` | with `"loosely": true`, `words` are compared without case, `_` and `$`. An operation needs that: for `ListAPIKeys` one generator of clients writes `listAPIKeys`, another one `listApiKeys` |
| `own` | with `"own": true`, it is a name of the language of this reader: not one that only another reader lists or has in a link. An operation of gRPC or HTTP is a name of each |
| `of` | it is in this other group too |

**If you are not sure, say more and not less.** A name that a group may have has to be in it. A name whose file nobody
listed counts as in every group that asks for a file. A hole that is too wide costs an answer. One that is too narrow
makes an answer wrong.

## Names

- A name of the repository's own code is the folder from the root, then the type and the function: `server/app.Server.Get`.
- Code from outside has its import path in place of the folder.
- A gRPC operation is `package.Service/Method`, as in the `.proto` file, in every language. This is how a client in one
  language meets a server in another one.
- An HTTP operation is `METHOD /path`, such as `GET /api/users/{}`, below.
- A function without a name belongs to the named one around it. Two things that would get one name are told apart by their
  place, such as `server/app.box@server/app/box.go:12.Get` for a type inside of a function.

- **A type and a field of Go** are names only with `--direct`, for `mitos uses`: `server/app.Server` and `server/app.Server.Addr`. `uses` leads to them from each declaration
  that writes the type, builds a value of it or selects the field. A call of a method is no use of its type, and a walk has neither of the two.

### Names in TypeScript

- The folder is the path of the file from the root without its ending, then the symbol: `web/src/orders.OrderPage.submit`. If two
  files differ only in the ending, both keep it: `web/src/orders.tsx.OrderPage`.
- **Not exported:** the same name. A module cannot have two things with one name at its top, so nothing tells them apart.
- **No name:** `export default () => …` is `web/src/orders.default`. `export default function Page()` is `Page`. A callback, a
  function inside of a function, or one in an object that has no name, belongs to the named thing around it.
- **No name, and put somewhere:** in `ctx.getApp = () => 2` in `Story`, `getApp` can be `story.Story.func1`, and not `Story`. This name
  has the links of its own code, and `Story` has them too. Any other expression that is put somewhere, such as `make()`, has its place in
  its name: `story.Story.func@7:12`.
- **Members with a name of their own:** methods, accessors and fields that can hold a function, of a class at the top of a file, and
  such properties of a constant object, as in `web/src/server.orders.get`. A constructor and fields with plain values belong to the
  class. A static member has the name that one of an object would have. `[Symbol.iterator]` is `@@iterator`.
- **The code at the top of a file** has the name of the file, `web/src/main`. Who imports the file runs it, and that is a link.
- **A name that is a symbol:** `[key]` of `class S { [key]() {} }`.
- **JavaScript before modules and classes:** `exports.get = …` and `module.exports = { get() {} }` are `lib/orders.get`, `X.prototype.get = …` is
  `lib/orders.X.get`, `app.use = …` is `lib/orders.app.use`, and `module.exports = …` of anything else is `lib/orders.default`.
- **From a package:** the package and the symbol, `@connectrpc/connect.createClient`. What each program has is `js.fetch`. The methods of
  its values, such as `map` of an array, are left out.
- **From a package of the repository itself** that has to be built: the source, `src/v2.ts` for `./dist/v2.d.ts`. So it needs no build.
- **A type without a name** gives its members their place: `web/src/orders.view.show@7:12` for `show` in `view(x: { show(): void })`. A function type that
  somebody calls, and that belongs to no named place, is `web/src/orders.all.type@3:24`.
- A type and a field with a plain value have no name here, because nobody says who uses them.

A line of a name can also say `"registered": true`, if code can use the name without writing it, and where its text is:
`file`, `first` and `last` (lines), and `of`, the hash of the text that was read. It is empty if the text is the one on the disk, as for Go. A name whose lines are inside of those of
another one, as `Server.Addr` and `Server`, is a part of it: who uses the part uses the whole. So the reader for Go gives no lines to a method of an interface, a field that can
hold a function, and a function without a name. The one for TypeScript gives none at all today.

### Names of HTTP operations

- The method is in upper case. There is no host and no query. A server that takes each method has `*` in its place.
- A `/` that the client writes at the end stays, as in `GET /api/users/`, since many servers tell the two apart.
- Each part is as a server reads it, so decoded: `a:b`, also if the code has `a%3Ab`. If a part has a `/`, a space or a sign such as `{`, `*` or `?` after that, it is `{}`.
- **`{}`** is one part of the path whose text is not known. A client that writes `/users/${id}` has it there, also if the value is not encoded.
  **That such a value has no `/` in it and is not empty is assumed**, and nothing checks it. A path that is only `/{}` is a hole, since such a value is most often a whole path.
  If a text stands next to the value, as in `/v${n}`, that has to be sure, by its type or by `encodeURIComponent`. In any other case the call is a hole.
- **`{prefix}`** as the first part, `GET /{prefix}/api/users`, is zero or more parts that only a run knows, for a client: a path prefix, a base address or the folder of a relative address.
  An address with a written host, such as `https://api.github.com/user`, has it too, since that server may not be ours. Only `location.host` and the like are. It is also
  right where nothing comes first. **Such a prefix is assumed to end where a part ends**: `base + "/users"` is `/{prefix}/users`. For `base + "users"` that counts only if the code itself says that a base ends with `/`, as
  in `base || "/"`.
- **`{**}`** at the end is one or more parts.
- Each side prints what its own code writes. No reader says that two operations meet: [`Cli/Route.lean`](../Cli/Route.lean) decides it. A name of this form that it cannot read is a hole.

**What the reader for TypeScript does** (`http.ts`). It starts at each place that has a client of the table in `clients.ts`, which it knows by its declaration, and works out the text of the address (`texts.ts`).
**An address, a method or a caller is known only by a form on this short list. Everything else is a hole with its place**:

- A text, a template, `+`, a constant, a member of an enum, `a ? b : c`, `a || b`, `a ?? b`, `String`, `encodeURIComponent`, `new URL`, `new Request`, `join` and `map` of a list that is written there, and a few more functions of a text.
- A variable that is a `const`, or that is written before this place and only below `if`, and that no function inside writes.
- A member of an object that is written there. **Each other name of the object, or of a part of it, counts like its own**: `const p = o`, `const { at } = o`, `{ ...o }`, `for (const x of list)`, the `x` of
  `list.forEach((x) => …)`, what `list.find(…)` gives, and the parameter of a function that gets it. If one of them is written, or goes to somebody who is not followed, the member is not known from there on.
- A field of a class that has one write, at its start or in the constructor, if no code writes to an object of this type without the name of the member, as `Object.assign(api, x)` and `api[key] = x` do.
- A condition can turn out both ways, unless what the call gives decides it. If the value asks twice for something that can change in between, such as `this.first`, it is not known. **If two conditions belong together and the code
  does not say so, as for `kind` and a list that is only full with that `kind`, an operation can be named that never happens.** Such a link is possible by the code of each side.
- A type that allows no `undefined` is believed. But the text can be empty. With `if (name)` or `name || "all"`, what comes for an empty `name: string` is no link, and a hole to exactly that operation: `sends GET /users only if name is empty`.
  So it is for `x || "all"` where nobody knows `x`. If that text can be in the path too, the hole is to all operations with the method.
- A function of the repository that surely is the one that runs, and that has only `if` and `return` around its results. A type is never a value: with `m: "get" | "post"` the method is not known.
- A client that no code of the repository changes. After `window.fetch = f`, or an interceptor that gives another address, its calls are holes. An interceptor that only replaces a word in the address makes
  holes of the addresses with this word. A change of the defaults, as in `client.defaults = x`, makes the base address unknown, so `{prefix}` is there. A change counts for the client that it is made to, and for each one
  if that is not known. A test does not count here: a file with `.test.` or `.spec.` in its name or in `__tests__`, one that uses a library for tests, and one that the settings of a test runner name.

A parameter leads on to each caller, and **the operation is at the function that makes it known**. With `get = (url) => fetch("/api" + url)`, who calls `get("/users")` sends `GET /api/users`.
What `get` sends for all of its callers is at `get(url)`, and `get` leads there by `takes`, so a question about `get` has it and one about a caller has only its own.
For that each mention of `get` is looked at, not only the calls. One that takes it out of an object, gives it another name, or hands it on is followed or is a hole there, and so is a call of `x.get()` where `x` is `any`.
An object of a client counts in each file that gets it. If it goes to a place whose type says something else, that is a hole: `run(axios)` with `run = (c: any) => …`, `on ? axios : other`, and `run(api)` if `api` has a client in a member.
So it is for a function that sends, under each name: `run(send)` after `const send = fetch`, or a function of a library. `(window as any).fetch` is `fetch`. For any other value of type `any`, a call of a member with the name of a client, such as `x.fetch(url)`, is a hole.
A hole goes to a group of HTTP operations, those with its method if that is known, so it opens nothing about gRPC.

`useSWR("/users", get)` counts as the call `get("/users")`, also with a function that gives the key, and `useSWRInfinite`. Without a function it calls the one that `SWRConfig` has. If the code has several there, it is a hole.
**A function of a library that takes what `fetch` takes** (`RequestInit` or `Parameters<typeof fetch>`) is one more `fetch`, if its JavaScript beside the types hands all of it on unchanged. If it does something else with
it, each call is a hole. If this reader does not run at all, nobody knows of such a function. In the same way `window.fetch = (...args) => real(...args)` changes nothing. A client that is known and not read, such as `got` or a `WebSocket`, is a hole at each call.
So is a file that is only read as text or does not compile, if it has a word of a client or the name of a function that sends for its callers.
**A server in TypeScript is not read yet.** Each file that imports one, such as `express`, `fastify` or `@nestjs/core`, or calls `createServer` of `node:http`, and each route of Next.js, is a hole in `serves` to the HTTP operations.

The reason of a hole has what is known: `no part of its path is known: …user` is a base address with `user` behind it. The base can end in the middle of a part, so this is no `/{prefix}/user`. The most common holes in real
code are this one, a page in a `.vue` file, `/api/files${path}` where `path` can have a `/`, and an address that a loop puts together.

`CliTest/testdata/pages` makes small pages with such forms, runs them in Node, and compares the output with what a server saw (suite `Pages`).

## Relations

A project follows a relation with a `[[wire]]`. The three files in [`wiring/`](../wiring) follow these:

| `rel` | From | To | In Go (`grpc.toml`) | In TypeScript (`grpc.toml`) | In Lean (`lean.toml`) |
|---|---|---|---|---|---|
| `uses` | code | code | a body calls, stores or passes the function | the same, and a file imports another | in five parts, below |
| `can-be` | code | code | a method of an interface can be the method of this type | a member of an interface, a type or a class can be the one of this class or object | not needed, below |
| `takes` | code | code | a function to its own parameter, if it only calls what is there | the same, and a function to one without a name in it that is put somewhere | not needed |
| `sends` | code | operation | the generated client method that calls it | the function that calls `client.get` of a client of Connect or protobuf-ts, and the generated method. For HTTP the function that knows the address, above | – |
| `serves` | code | operation | the method that a server registers for it, and the function that a router of HTTP has for a path, with the one that gives it, `planHandler(s)` | the function that `router.service` or `router.rpc` gets for it | – |
| `forwards` | operation | operation | a gateway that turns a request of HTTP into a call of gRPC (`http.toml`) | – | – |
| `states` | – | – | – | – | `theorem small : two < 3` states `two`: its type has it |
| `computes` | – | – | – | – | `def big := two * 2` computes with `two`: its value has it |
| `proves` | – | – | – | – | a proof that needs `two`, also if only a tactic took it |
| `names` | – | – | – | – | the source writes `two`, or a sign of a syntax `two` of the project, and the compiled file does not keep it |
| `runs` | – | – | – | – | the compiled program runs `two` for it, or before it, and no term names it: `@[extern "c"]` and `@[export c]`, `implemented_by`, `csimp`, and `initialize`. A syntax `runs` its macros too |

- **`uses`** says that one names the other. It does not say that a call happens. A function that is stored here and called
  there is found here, and the next point says how it is found there. Lean splits it, because a change to a proof goes no further than the proof,
  and because what a declaration rests on is not all that runs for it.
- **A call through a value** is the easy one to lose: `b.sync()` where `sync` is a field, or `f()` where `f` is a parameter. A reader that says
  `read` for `uses` has to lead to each function that can be there, or give a hole ([#1769](https://github.com/kitimark/mitos/issues/1769)).
  The one for TypeScript follows the place: `can-be` leads from the field, the property or the parameter to what is put there.
- **Where a value lands**, the reader for TypeScript compares its type with the type that is asked for, member by member, as the type checker does. In `view(new Page())`
  with `view(x: { show(): void })`, `show` of the type leads to `Page.show`. A list, a `Map`, a promise and a cast are places like any other. A function type that stands in no
  named place, as in `Map<string, () => void>`, leads to each function that is put there. An `any` that lands where members of the repository are asked for is a hole
  from these members, to what has their name. All this holds as long as no value has another type than the checker says.
- **`can-be`** goes from what the caller sees to what can run. It is needed where a call names only the interface: `s.Area()` in
  Go names `Shape.Area`, and `Square.Area` runs. Give a link for each type that fits, also if nobody passes it. In Lean the
  call itself has the instance as an argument, so `computes` leads to it. An instance `states` its class.
  A method of a generic interface in Go has one name more for each type argument that is known, `iter.It.Next(of int)`. Who calls it there leads to that name, and so not
  to a type that has the method for another argument. A question about `iter.It.Next` is about each of these names too: who leads to one of them leads to it.
  The code of a method that replaces one is not the same: `Own.get` leads to `Base.get` only by `super.get()`. But to the type checker of
  TypeScript a `Base` can stand where an `Own` is asked for, if both have the same members. So who calls `own.get()` gets a link to both, unless
  the value is known, as in `new Own().get()` and `this.get()`.
  Two classes that only have members with the same names are linked too, by their form. In TypeScript each can stand where the other is asked for, and one object can have
  both types, so nobody sees each place where a value of the one lands. Such a link only fits, and an answer does not call it written.
- **What the language calls** has no name in the code. The reader for TypeScript leads from `for … of`, `...list`, `[a] = list` and `yield*` to
  `[Symbol.iterator]` and `next`, and from a template, `+`, `x++`, `<` and the like to `toString`, `valueOf`, `[Symbol.toPrimitive]` and `[Symbol.toStringTag]`. So it does
  for `then` where a value is waited for, also after `return` in an `async` function, for `toJSON`, `[Symbol.dispose]` and `[Symbol.hasInstance]`, for the symbols that a
  text or a list asks for, such as `[Symbol.replace]`, and for `React.createElement` or `jsx` behind `<View />` if the repository has it. Only such members of the
  repository count. Where nothing is known of the value, it is a hole to them.
- **A type that ends up in the JavaScript:** with `emitDecoratorMetadata`, and for Angular, a decorated class uses the classes that the types of its constructor name.
- **A member by its key:** `get(api, "update")` with `get<K extends keyof Api>(a: Api, key: K): Api[K]` uses `Api.update`, where the text stands.
- **A getter behind a plain member:** with `interface I { size: number }` and `class S implements I { get size() {} }`, who reads `x.size` of an `I` leads to `I.size`, and
  that to `S.size`. So do `{ ...x }`, `const { size } = x`, `JSON.stringify(x)`, `Object.values(x)`, a proxy and `Object.defineProperty(x, "size", { get })`. Such a member has a
  name only if a getter, a setter or a proxy can stand there.
  If the key is only named by the callers, as in `lazy(o, "size", get)`, the texts that they give count, also through several functions, a loop over a list and an
  object of options. If no type says which object gets the getter, it can stand for each member of the repository with that name. So it is for a getter that
  `Object.getOwnPropertyDescriptors` copies. A getter also stands behind each plain member of a type that its object fits, because the object can go through an `any`.
- **A member that a library declares** has a name if a class or an object of the repository stands there: `js.Map.get@library` leads to `Cache.get` once a `class Cache extends Map`
  lands where a `Map` is asked for. A library that gets a value runs those of its members that the types of the library ask for.
- **What a library runs by itself** (`library.ts`): a call of a method of a package leads to all that a class of the repository put in place of a method of that package, if the
  value can be such a class: `x.resume()` leads to `S._read`. For the language it is a short list, such as `exec` for a `RegExp`. `x.emit("a")`, `controller.abort()` and
  `stream.push(x)` lead to who listens to that event, and `console.log(x)` to `[inspect.custom]`. `emit` and `dispatchEvent` stay a hole too, since a listener can be added in a way that nobody sees.
- **What a library puts somewhere** counts as put there by the code: `Object.assign(x, { f })`, `Object.defineProperty(x, "f", { value })`, `Reflect.set`, each
  member of a `new Proxy(x, handler)`, and `this` in `f.call(x)`. What stands before the dot is `this` too, if the function says what it asks of that.
- **A whole module as a value** (TypeScript: `import * as users`) is no use of each thing in it. `(users as any).get` names `get`. If an interface or the
  type of a list gets the module, `can-be` leads from its members to what the module exports. If a library gets it under its own type, that is a hole to all
  that it exports, unless a text next to it names one, as in `spyOn(users, "get")`.
- **What a function without a name takes from around it** needs a link of its own. With `const f = () => a()` and `slot.run = () => f()`, what is in
  `slot.run` leads to `a`. Only a variable that plainly holds a function is followed like this. For a parameter, a list, a caught error or an
  object that somebody else can fill, it leads to the function around it, so `Story.func1` can be a user of `Story`.
- **A constant object** `takes` the functions in it (TypeScript). So an answer about the object has them, and who writes `routes.get` leads to `get` alone. If a library gets
  the object under a type that does not say what it asks for, that is a use of each function in it.
- **`takes`** is followed only from what a question is about, and not from code that the walk comes to. With `func run(f func()) { f() }`,
  `func A() { run(x) }` and `func B() { run(y) }`, `can-be` leads from the parameter `run(f)` to `x` and `y`. If `uses` led from `run` to
  `run(f)`, then `A` would lead to `y`. The rule is: print `takes` and not `uses` only if **each caller has a link of its own to what it hands
  over**, also if that is a field or a result, and if nothing keeps what is in the parameter: no field, variable, result, closure that
  another function can call, or library. A closure that calls the parameter `takes` it too, since a question can start there. If one of these is not sure, print `uses`. That way is too wide and loses nothing. A method of an
  interface `takes` the parameters of the methods that it can be. If a closure goes to a function that only calls it, as in `func run(f func()) { do(func() { f() }) }`,
  then `do` `takes` `run(f)` too, since a question can start at `do` and nothing of `uses` leads on. So does each place that keeps such a closure. A reader that never prints `takes` is right too.
  The one for TypeScript prints it for `run(f)` if each use of `f` calls it, looks whether it is there, or hands it on to such a parameter, and if nobody
  uses `run` as a value. In any other case, such as a parameter that goes into a field, `run` uses `run(f)`. Only a list of the rest, `...f`, and a pattern have no
  name of their own, and there `run` stands for them. The class stands for its constructor, as in `Store(f)`. `run` also `takes` a function without a name in it, since `run` has the
  same links itself, but for what its callers hand over.
- **What Go runs before `main`:** `main` `takes` the start of each package that its program imports, `app.init`. That is each function with this name, and it
  `uses` each variable of the package that is made with a call of code of the repository. So a question that starts at a `main` has what an `init` sets up, such as the commands
  of a program, and one about another function has not.
- **What no expression of Go names** is followed where the source says it: `//go:linkname`, the names in the assembly of a package, and C, which can call each
  function that Go exports to it.
- **`sends` and `serves`** both point at the operation, so that neither side has to know the other. What a server runs around each of its operations, such as an
  interceptor, serves them too. Give the function that
  has the name of the operation in its hand. `uses` leads from there to its callers.

- **A hole of `sends` or `serves` can end at an operation of HTTP** that says what is known, such as `"to": "GET /api/{**}"`. Then it opens only the answers about what
  meets it, and not all. Without an end it opens each answer that comes to an operation, also one of gRPC, so give it at least a group: `"under": ["GET ", "POST "]` has each
  operation with one of these methods.

## When a hole is needed

Print one for each place where a link can be that you did not print. These are the usual ones:

| What the reader meets | In Go | In TypeScript | In Lean |
|---|---|---|---|
| Code that does not compile, or is not built | a hole in each relation, for the whole module | a hole in each relation, from each name of the file. An error of types only is no hole, but a name that is not found is one | a hole from the file, to what its text names |
| A name that is computed at run time | `Invoke(ctx, "/a.B/" + name, …)`: a hole in `sends` from this function | `x[name]()`: a hole from this function, to each member if the type of `x` is known, to each function that is used as a value if the type has none, and to everything if the type is not known | `#eval` that makes a name from a text: a hole from the file |
| An address that only a run knows | not read yet | `fetch(url)`, where nobody says what `url` is: a hole in `sends`, to the HTTP operations with this method. `HEAD` opens those with `GET` too, since a server answers it there | – |
| A file of the repository that is not there, such as one that a tool makes | – | `import { run } from "./gen"`: a hole in `sends` from who uses it, to the HTTP operations, since that file can send any request | – |
| A server that is not read | not read yet | a file that imports `express` or the like: a hole in `serves`, to the HTTP operations | – |
| A value whose type is not known | a server that is registered through a stored function: a hole in `serves` to its operations | `x.get()` where `x` is `any`: a hole from this function, to what is named `get` | – |
| Something that leaves no trace | – | – | a `simp` theorem that holds by `rfl`, a `simproc`, and what an attribute of a library registers, as for `positivity` of Mathlib: each declaration that has something of a library can run it |
| A library that is missing | a hole in each relation, between the names that the module can lead to | a hole from each function that uses the import. The reason names node_modules if there is none | the file is not built |
| Another library for the same job | not seen, below | a hole in `sends` and `serves` from each name of a file that imports `nice-grpc`, `@grpc/grpc-js`, `grpc-web`, connect-query or Connect 1, or an interceptor of `@protobuf-ts` | – |
| Code in a file that is not read | – | a bundle or a minified `.js`, `.vue`, `.svelte`, `.astro`, `.mdx`, and `.html` of Angular: a hole from the file, to the names and the operations that its text has | – |
| The tool itself is missing | end with an error. Mitos makes it a hole in each relation | the same, such as no `node` | the same |

A place that you know of and cannot make a hole of is a limit. Write it where a user reads it, since the answer will not say
it. Today these are:

- **Go:** when a library calls what it was given, such as a handler. A server with a setting in front of all its paths, such as a base path from a file: each of its routes is a hole, and none is known. To name them behind an unknown start is the next step. A router of HTTP that is not the one of Go, chi, gorilla, gin, echo or `common/route` of Prometheus, and what such a router does if no route fits and a field says so, like `NotFoundHandler` of gorilla. A library that hands a value on to another one, which looks for an
  interface of its own. What the library of protobuf does with a message. A value of type `any`
  that comes out of a library, or through a call of a function that is a value. Code for another system. Tests are read only for a question about direct uses.
- **TypeScript:** a value that has another type than the checker says, such as a cat in a list of dogs that somebody took for a list of animals.
  A getter under a key that nobody says, such as one that a function gets which was handed on, and one behind an `any` that lacks a member of the type.
  A library that keeps an object and calls it later, but for who listens to an event under a plain name, and for `emit` and `dispatchEvent`, which are holes. `Error.prepareStackTrace`. A function that a library returns and that the
  library's own types describe counts as one of the library, also if your code gave it to the library elsewhere. A plain value that is taken from an
  `any`, if no function has its name and nobody else gets it. Tests are read like all other code.
  A package that sends HTTP requests or serves them, and that `clients.ts` does not name. One that gets a client of axios and changes its requests, such as a cache.
  If a package is not installed or has no types, a call of something from it is a hole where it gets a text that begins with `/` or `http`. Any other use of it says nothing, as in `send({ url: "/users" })` and `send(url)` with a `url` that nobody knows.
- **Lean:** code in C outside of the project that calls what is exported, a changed option in a lakefile, and a name that a tactic puts together from parts of words.

## A question about direct uses

`mitos uses` asks who has to change. For that Mitos adds the words in `direct` of the reader (`Cli/Reader.lean`) after the root, and keeps the output apart.
The one for Go then reads the tests too, and prints each place of a use, also of a function by itself. It leaves out what a function without
a name uses, since that is a use of the function around it too. Names in a test are in the list `apart`, the same one that has code which only tests import, so an answer can show
them after the others. The package `api_test` in the folder `api` has the names `api_test.TestGet`. A call in a test is no call for an extension.

### What a type checker does not resolve

A reader that cannot know all ways to a thing prints one line `{"resolves": "TypeScript"}`. `uses` then never says a plain "none" of a name of it: it lists what is resolved, and the holes that can reach the name.
None of them opens the answer, so one picture that is not found does not take the rest away. Each reason gets its kind by a sentence with `direct`, and the answer has one line for each kind. The one for TypeScript has them in
[`lines.ts`](ts/lines.ts). The one for Go prints this only in a module where a file or a package is missing or has an error.

With `"only": true` the holes with these reasons are places where a name can be used and nobody resolved it. `o[key]()` has one, since `o` can have more than its type says. They do not open a walk of `mitos ask`: with no other hole it says `none that TypeScript resolves` and names them.

**What the checker resolves has to be printed, always, and with each line.** That is what `uses` promises ([`Wired.direct_resolved`](../Cli/Proofs/Uses.lean)). It is compared with `findReferences` of TypeScript, and with
[`Suite/Hidden.lean`](../CliTest/Suite/Hidden.lean), where each program hides a use that has to be listed or named as a place.

For TypeScript [`written.ts`](ts/written.ts) goes through all code once more, and names each place that has the text of a name and that the checker does not resolve, whatever the form of the code around it.

## The calls that an extension wants

Mitos passes names after the root, such as `bus.Client.Publish`. For each call of a function whose name is one of them or ends
with one after a `.` or a `/`, print one line, so that an extension parses no source of that language:

    {"unit": "Go module .", "call": true, "from": "web.Buy", "to": "bus.Client.Publish", "path": "web/web.go", "line": 9,
     "args": [{"text": "order.paid"}, {"name": "web.handle"}, {}]}

`text` is a constant text, `name` is a function or a variable of a package, and `{}` is anything else. A function that is named and
not called has no `args`. If it is kept and called from somewhere else, print that call too, from where it is and with its
arguments: `s.publish("order.created", …)` is a call of `bus.Client.Publish` if the field `publish` can be that function.
A reader without such calls ignores these names, as the one for Lean does.

## How Mitos runs a reader

An entry in `readers` of [`Cli/Reader.lean`](../Cli/Reader.lean) has the file that turns the reader on, its sources, and the command
that builds it. It is built once for a user, in `~/.cache/mitos`, and again if the version of Go or of Lean is another one. Of the
folder that it is built in, only the program `reader` stays, so a build that needs more puts that one folder up. Its output
is read as JSON once. Then it is kept under `.git` as a table with the same facts ([`Cli/Found/Kept.lean`](../Cli/Found/Kept.lean)), until something that the reader
asked the disk has another answer. A table that was damaged is read again ([`Cli/Sealed.lean`](../Cli/Sealed.lean)). If a file changes while a reader runs, its
output is not kept. A reader changes nothing in the project. It exits with an error if it could
not read, and never with half of an output.

### What a reader asks the disk

A reader prints each thing that it asked, and `mitos` asks the same again before it uses what is kept. If every answer is the same, a new run would find the same.
[`Cli/Asked.lean`](../Cli/Asked.lean) has the proof, also for a reader whose next question depends on the last answer. So a changed README reads nothing again, and what
counts does not depend on Git: a file behind a link, one that Git ignores and one outside of the repository are questions like any other.

| `asked` | With | The answer |
|---|---|---|
| `file` | `path` | its text, or that it cannot be read |
| `there` | `path` | nothing, a file or a folder. Ask this too where nothing is: a new file there can be the one that an import means |
| `folder` | `path`, `ends` | its folders, and its files that end with one of these |
| `beside` | `path` | the files next to it with its name and an ending, such as `web/app.ts` for `web/app` |
| `real` | `path` | where links lead |
| `variable` | `name` | a variable of the environment |
| `command` | `run`, and if needed `path` for its folder | what it prints. A list of files from Git is one |

A path is from the root or a whole one. **A question that is left out makes an old answer possible**, so ask too much and not too little. The one for Go follows the rules by which Go
looks for packages, since Go does not say what it read. It does not ask for what Go keeps in GOROOT and in its cache of modules, which never changes for one
version. The one for TypeScript stands between TypeScript and Node, and notes each path. A new file in Go is a question of it too, since names depend on which folders have Go. The one for Go misses a header of C outside of the package, and a `go` that is replaced by another one with the same version.

**The one for TypeScript and JavaScript** needs Node.js 20 or newer and npm. It is written in TypeScript itself. The first question
installs TypeScript 6.0.3 by a lock file with hashes, and builds the reader with it, so a type error stops the build. The version of the
project does not matter. It is version 6 because version 7 is not faster here. Since 7.1 a program can ask its type checker, and that gives the same links. But the checker is a process
of its own, and each of the million questions about Renovate goes there as a message: with all answers kept and the questions of a file asked at once, the same reader took 162 s
and 6.6 GB, and 136 s and 5.6 GB with 6.0.3 (one run each, December 2026). Six forms of old JavaScript would also lose the function that a call means. The reader may use three quarters of the memory
of the machine, unless `NODE_OPTIONS` says a size: Node alone stops at 2 to 4 GB, and all of Renovate needs more than 4. Each `tsconfig.json` is a unit,
with those that it refers to. TypeScript that none of them has is read too, with common settings. The operation of a call is in the
comment `@generated from rpc` that `protoc-gen-es` 2 writes above the method that the type checker finds. So a wrapper around `createClient`,
a client that is taken apart, and one behind an interface are followed.

**A client of protobuf-ts** has the names in the generated code: `new ServiceType("shop.Orders", [{ name: "Get" }])`, with `localName` if the method has
another name than the operation in lower camel case, or the list in the class (version 1). If neither can be read, as in a `.d.ts`, the comment
`@generated from protobuf rpc: Get` says it. Who calls the method of the class, of its interface, or of a type that is made from one of them, such as
`Remote<IOrdersClient>`, sends the operation. These are holes: a call of a transport or of `stackIntercept` by hand, `Orders` or `client.methods` where
somebody gets it as a value, and a generated method whose name is not found. A server that protobuf-ts generates is not read.

**JavaScript** is read by the same reader and the same checker. A file that no `tsconfig.json` has is read with `allowJs`, so a project needs none.
Most parameters are `any` there, so a name can be missing from more answers: `x.get()` can be each `get`, also one that is stored in an object inside of
another function. A value of a package without types counts as code of that package, as it would with types. `inherits(Dog, Animal)` and
`Dog.prototype = Object.create(Animal.prototype)` give `can-be`. Mixins such as `Object.assign(X.prototype, …)` do not: the call is a hole.

**Files of tests** that Vitest or Jest runs are in a line `alone`. [`alone.ts`](ts/alone.ts) decides which, from the files `package.json`, the configs and the text of
the code, and [the README of `mitos`](../README.md) says when it leaves one out.

**When it runs.** If the repository has a `tsconfig.json` or a file of JavaScript, but not for one in `node_modules` or `testdata`. A program in Go can have a few such
files and no Node. So if this reader fails, and no package, lock file or source has the word `grpc`, `connectrpc` or `protobuf-ts` in small letters, the failure opens no answer: that code
cannot lead to Go or come from it. `mitos doctor` says so, and how many files it read as JavaScript. Only a question about a name that is not found says that the reader failed. In the same case the reader prints no holes for
`sends` and `serves`. A client that a private package hides, without one of these words in a lock file, is not seen.

**The one for Go** loads each module with the `go` of the user. If Go refuses one, or does not find a library, the reader loads it once more with a
`go.mod` of its own, which needs no network and changes no file. It replaces each module with the folder that has it: one of the repository if a
`replace` or a `go.work` says so, or the one in the cache of Go for exactly the version that the real `go.mod` writes down. So a missing `go.sum` or a version of Go that is
not here loses no link. If an import is still not found, the module gets a hole in each relation. Its ends are what it can lead to: its own folder, the
modules of the repository that its `go.mod` or its `go.work` replaces, uses or requires, and code from outside. Another module of the repository is not in
it, also not through a library: Go would read a copy of that module, and its names start with its path and not with a folder. The holes have no ends if the
`go.mod` cannot be read, or if an import is not found and the `go.work` or the imports of a file cannot be read. A version is what the `go.mod` says, also if a library that nobody can fetch would ask for a newer one.

## What `mitos show` asks

`mitos show` has readers of its own, [`show/`](show) for Go and [`ts/show.ts`](ts/show.ts), since it asks for something else: where the declarations of some files are. They only parse. One gets the root and maybe a word, and on its
input the files, with a zero byte between them. With a word it can leave out each name that does not end with it. Lean needs none, because [`LeanText`](../Cli/LeanText.lean) is a part of `mitos`. The parser of Lean cannot do it: it
needs what a file imports, built.

A line has six parts with a tab between them: kind, name, the number of the file in the input, first line, last line, and the line of a syntax error if the place can be wrong because of it.

| Kind | What it is |
|---|---|
| `named` | A declaration. Its lines have its comment and its attributes |
| `part` | A field or a method of an interface. Only a question with its name means it. A line in it means what it is a part of |
| `unnamed` | A group such as `const (…)`, a test or a command. Only a question with a line means it |
| `unread` | A file that cannot be read |

The names are those of the reader for the same language. For TypeScript both get them from [`names.ts`](ts/names.ts).

## The test that every reader passes

    lake --dir cli test -- Contract

[The suite](../CliTest/Suite/Contract.lean) has one small project for each language and one more for old JavaScript, and asks `mitos` the same five things: a use,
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
