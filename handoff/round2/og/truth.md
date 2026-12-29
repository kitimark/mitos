# Truth for questions G, at a93d300dba405e641cc7114fb6927d7907dce961

Made from the compilers, without mitos and without grep.

- Go: `gotruth/main.go` (go/packages, go/types, SSA, call graphs static, CHA, RTA, VTA; x/tools v0.54.0) -> `go.json`, queries in `q.py` -> `q.out`. `gotruth/extra` has closures, constants and calls through a value.
- TypeScript: `tstruth/truth.cjs` (TypeScript 6.0.3, on a copy of the folder with its packages in `ts-src/`) -> `ts.json`. `tstruth/ls.cjs` compares with `findReferences` of the language service: 140 targets, 0 differ.
- A closure counts as the named function around it. Files are below `cli/readers/go` or `cli/readers/ts`. Names are without the package.

## G1. `(*reader).hole` (main.go:143): 6 functions, 11 calls
`(*reader).names` code.go:214; `(*reader).unloaded` main.go:1469; `(*reader).service` services.go:65, 92; `(*reader).registrations` services.go:189;
`(*reader).connectServes` services.go:745, 765, 768, 773; `(*values).calls` values.go:1576, 1595. Never used as a value.
Trap: `hole` is also a local closure in `brokenHoles`, `brokenRegistrations` (a parameter) and `lostHoles`. These are no calls of the method.

## G2. `(*values).hole` (values.go:1075): 1 function
`(*values).call` values.go:1025.

## G3. `reader.dynamic`
- Write (an element): `(*reader).names` code.go:171; `(*reader).implementations` code.go:288; `(*library).late` library.go:392 (its closure `link`); `(*reader).register` services.go:255, 262.
- `main` main.go:1554 makes the map in the literal of `reader`. It counts as a write if an initialization does.
- Read: `(*reader).implementations` code.go:272, 287; `(*values).loseAll` values.go:1733; `(*values).strangers` values.go:2045.
- `implementations` does both. Nobody assigns the field itself (`r.dynamic = ...`), so by the strictest reading only `main` sets it.

## G4. `(*values).solve` reaches 30 functions (without itself)
Directly: `values.join`, `values.give`, `values.loseParams`.
- values.go (24): core, fits, holder, open, place, single, and of `*values`: add, both, field, fields, foreign, function, give, holds, hub, join, lose, loseParams, outer, param, pass, typeName, variable, who
- code.go (4): named, `reader.name`, `reader.owner`, `reader.wanted`
- main.go (2): `reader.at`, `reader.emit`
The closure over names used, CHA, RTA and VTA agree on 30. The static call graph has 28: it lacks `values.both` and `reader.emit`, called in `hub` in the body of a `range` over a function, which SSA makes a function that the iterator calls.

## G5
- `registrations` -> `hub`: **NO**. It reaches 36 others by the names used, and `hub` is not among them. All closures that it leads to `each` with are its own or of `held`, `connectSends`, `connectServes`. The one function kept in a field on the way (`held.hidden`) comes from `hiddenValues`, which is reached.
  CHA, RTA and VTA say yes, `registrations -> each -> closure of functions -> hub`. That way is false: they do not tell the callers of `each` apart, and only `functions` hands over that closure.
- `brokenHoles` -> `emit`: **YES**, one step: main.go:842 (`r.emit(...)` in the closure `hole` of `brokenHoles`).

## G6
- `fits` (values.go:472): `(*values).hub` values.go:556, and itself (values.go:482, 495, 505 twice, 508, 511, 514, 517).
- `(*library).fits` (library.go:148): `(*library).becomes` library.go:282; `(*library).asAny` library.go:336, 343; `(*library).late` library.go:439.
- (TypeScript has `implementations.fits` too: `implementations` implementations.ts:80.)

## G7. `(*reader).each`: 6 functions hand it something, in 9 calls
| Who | Handed | Named functions of the package that it calls |
|---|---|---|
| `(*reader).module` main.go:279 | closure | none (it fills `r.bodies`) |
| `(*reader).module` main.go:284 | the method value `r.code` | runs `(*reader).code` itself |
| `(*reader).registrations` services.go:175 | closure | function, isDesc, object, reader.at, reader.hole |
| `(*reader).registrations` services.go:205 | closure | reader.at, reader.holeFromMethod |
| `(*reader).held` services.go:414 | closure | none |
| `(*reader).held` services.go:421 | closure | held.give; in inner closures also callee, function, isType, object, structOf |
| `(*reader).connectSends` services.go:640 | closure | reader.name; inner: callee, function, isFunc, held.operations, reader.at, reader.emit, reader.end |
| `(*reader).connectServes` services.go:711 | closure | inner only: callee, fieldIn, function, isFunc, isType, held.operations, held.paths, reader.adapted, reader.at, reader.emit, reader.end, reader.hole, reader.name, reader.named |
| `(*reader).functions` values.go:1861 | closure | reader.name, values.declaration, values.function, values.param |
Reading: "directly" includes the closures inside (mostly given to `ast.Inspect`, which runs them at once). By the strictest reading only what is not marked "inner" counts, and the two of `registrations` have none. The closure at services.go:175 also calls the local closure `note` of `registrations`, which calls reader.register and reader.at.

## G8. Only `main`
Each of the other 180 functions and methods is named by another one, and is reachable from `main`. No function is used only by itself. `anyVersion` and `(*reader).parse` have no call in the package. They are handed to `modfile.Parse`/`ParseWork` and `packages.Config.ParseFile`, so they are used.

## G9. `registrations` uses directly 11 functions and methods
- code.go: function
- main.go: `(*reader).at`, `(*reader).hole`, `(*reader).each`
- services.go: isDesc, object, and of `*reader`: register, holeFromMethod, held, connectSends, connectServes
(Also the types service, registered, held, and the fields `ops` and `passes`.)

## G10. Class `Out` (out.ts)
| Member | Direct users |
|---|---|
| close :99 | main.ts read |
| linkSubclasses :82 | main.ts read |
| folders :193 (private) | out.ts Out.close |
| say :53 (private) | out.ts Out.name, Out.link, Out.call, Out.hole |
| name :59 | code.ts Code.read; main.ts readAsText |
| link :65 | out.ts Out.linkSubclasses; program.ts Program.link; imports.ts Imports.statement; implementations.ts implementations; main.ts linkBuilt |
| call :71 | code.ts Code.asked |
| hole :73 | out.ts Out.close; program.ts Program.hole; rpc.ts register; main.ts read |
| unknown :79 | out.ts Out.close; program.ts Program.unknown; main.ts linkBuilt, readAsText |
| isWanted :51 | code.ts Code.asked |
| asked :50 (getter) | code.ts Code.call |
| constructor :48 | main.ts read |

## G11. What only `main.ts` leads to
Reading: all users are in main.ts, so no code of another file leads to it.
- Of other files: `Out.linkSubclasses`, `Out.close` (out.ts); `Code.read` (code.ts); `implementations`, `inheritance` (implementations.ts); `projectsOf`, `Workspace.program`, and the field `Workspace.names` if a field counts (projects.ts). Also the constructors of `Out`, `Names`, `Program`, `Code`, `Workspace`: only `read` makes them.
- In main.ts itself: clashes, otherExports, linkBuilt, readAsText, carries, read.
- By another reading ("dead without main.ts") the answer is everything, since main.ts is the only entry of the program.

## G12
TypeScript:
- imports.ts:13-14 `otherClients` (`nice-grpc`, `nice-grpc-web`, `nice-grpc-common`, `@connectrpc/connect-query`, others), read in `Imports.isOtherClient` imports.ts:102: the import is of a client that is not read, so `Imports.statement` makes a hole in `sends` and `serves` of the file. Also in `Imports.require` imports.ts:65, the same for `require`.
- imports.ts:103 `Imports.isOtherClient`: `@connectrpc/connect` of version 0 or 1 counts as such a client too.
- rpc.ts:39 `register`: `.service`/`.rpc` is a registration only if it is declared in the module `@connectrpc/connect`.
- main.ts:76 `carries`: `/grpc|connectrpc/` in a source, package or lock file. If none has it, no holes for `sends` and `serves` are printed (`Out.carries`).
Go (no `nice-grpc` there):
- services.go:294-295: the constants `connect` = `connectrpc.com/connect` and `connect2` = `.../v2`. Used in
  `speaksGrpc` main.go:221 (the text of the files of a dependency has the import: keep the bodies of its functions), `usesConnect` services.go:308 (the package imports it: read it, also outside of the repository),
  `held.give` services.go:407, `held` 432, `held.operations` 615, 629 (which values say the operation), `connectSends` 673, 681, 683 (which call sends), `connectServes` 755, 764, 767, 772, 777 (what serves, or a hole).
- main.go:991 `describesService`: the word `connectrpc` with the word `Method` in code that does not compile: it can say which method serves an operation, so holes in `serves`.
Outside of the question's folder: `cli/Cli/Reader.lean:52` has `grpc|connectrpc`, the same decision as main.ts:76.
