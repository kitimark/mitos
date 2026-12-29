# Arm mitos, slice gm, revision a93d300dba405e641cc7114fb6927d7907dce961
Go files are in `cli/readers/go/`, TypeScript files in `cli/readers/ts/`. `funcN` is a function literal inside the named one.

## G1
`(*reader).names` code.go; `(*reader).unloaded` main.go; `(*reader).service`, `(*reader).registrations`, `(*reader).connectServes` (lines 745 and, in a closure, 765) services.go; `(*values).calls` values.go (`v.r.hole`). 6 functions.
sure: COMPLETE. It gives one line for each function, so a function can have more call sites than the line shown.

## G2
`(*values).call` values.go (1025). 1 function.
sure: COMPLETE.

## G3
No answer. mitos knows functions, methods and package variables, and no fields: `nothing is named reader.dynamic`.
not sure: not answerable with mitos.

## G4
30 besides itself.
Directly: `(*values).join`, `(*values).give`, `(*values).loseParams` (values.go).
Through others, values.go: `core`, `fits`, `holder`, `open`, and of `*values`: `both`, `field`, `fields`, `foreign`, `function`, `holds`, `hub`, `lose`, `outer`, `param`, `pass`, `typeName`, `variable`, `who`.
code.go: `named`, `(*reader).name`, `(*reader).owner`, `(*reader).wanted`. main.go: `(*reader).at`, `(*reader).emit`.
File not given by mitos (all are used only from values.go): `place`, `single`, `(*values).add`.
sure of the set (COMPLETE); mostly of the files, because mitos never prints where a function is.

## G5
`registrations` to `hub`: NO. Confirmed the other way: `registrations` is not among the 47 that reach `hub`.
`brokenHoles` to `emit`: YES, 1 step: main.go:842, in the closure `hole` of `brokenHoles`.
sure.

## G6
`fits` (values.go): `(*values).hub` values.go:556.
`(*library).fits`: `(*library).becomes` 282, `(*library).asAny` 336, `(*library).late` 439, all library.go.
sure: COMPLETE.

## G7
`each` is handed something by 6 functions at 9 places, and runs it as `visit(p, d, o)`:
- `(*reader).module` main.go:279: a closure that calls no function of the package.
- `(*reader).module` main.go:284: the method `(*reader).code`, which calls `name` and `names`.
- `(*reader).registrations` services.go:175: `function`, `isDesc`, `object`, `at`, `hole`, and the local closure `note` (func1).
- `(*reader).registrations` services.go:205: `at`, `holeFromMethod`.
- `(*reader).held` services.go:414: none.
- `(*reader).held` services.go:421: `isType`, `held.give`, `object`, `structOf`, `function`, `callee`, and a local closure (func3).
- `(*reader).connectSends` services.go:640: `name`, `at`, `end`, `emit`, `connectCalls` (variable), `function`, `isFunc`, `callee`, `held.operations`.
- `(*reader).connectServes` services.go:711: `function`, `adapted`, `name`, `at`, `emit`, `end`, `named`, `hole`, `isFunc`, `callee`, `held.paths`, `held.operations`, `isType`, `fieldIn` (and the variable `connectHandlers`).
- `(*reader).functions` values.go:1861: `(*values).function`, `(*values).param`, `(*reader).name`, `(*values).declaration`.
mostly: the lists include what closures nested in the handed one call.

## G8
None. Only `main` (the entry) has no user. All 188 named functions, methods and package variables that mitos lists were asked, and all are reached from `main`.
sure, given that tests do not count. It took 188 calls of the program in a loop (73 s).

## G9
code.go: `function`.
main.go: `(*reader).at`, `(*reader).each`, `(*reader).hole`.
services.go: `(*reader).register`, `(*reader).held`, `(*reader).connectSends`, `(*reader).connectServes`, `(*reader).holeFromMethod`, `isDesc`, `object`.
sure of the 11 names (COMPLETE); sure of the files, but these came from a detour (where each of them itself calls something).

## G10
- constructor: `read` main.ts
- `close`: `read` main.ts
- `linkSubclasses`: `read` main.ts
- `hole`: `read` main.ts, `Out.close` out.ts, `Program.hole` program.ts, `register` rpc.ts
- `link`: `implementations` implementations.ts, `Imports.statement` imports.ts, `linkBuilt` main.ts, `Out.linkSubclasses` out.ts, `Program.link` program.ts
- `name`: `Code.read` code.ts, `readAsText` main.ts
- `unknown`: `linkBuilt` and `readAsText` main.ts, `Out.close` out.ts, `Program.unknown` program.ts
- `call`: `Code.asked` code.ts
- `asked` (getter): `Code.call` code.ts
- `isWanted`: `Code.asked` code.ts
- `say` (private): `Out.name`, `Out.link`, `Out.call`, `Out.hole` out.ts
- `folders` (private): `Out.close` out.ts
mostly: `close`, `name`, `asked`, `folders` and `linkSubclasses` are OPEN because of parameters at program.ts:87 and values.ts:125. I read both: they are local callbacks, so nothing should be missing.

## G11
Read as: all its direct users are in main.ts (the same set as "no function outside main.ts leads to it").
In other files: `Code.read` code.ts; `implementations`, `inheritance` implementations.ts; `Out` (constructor), `Out.close`, `Out.linkSubclasses` out.ts; `Program` (constructor) program.ts; `Workspace` (constructor), `Workspace.names`, `Workspace.program`, `projectsOf` projects.ts.
In main.ts: `read`, `carries`, `clashes`, `linkBuilt`, `otherExports`, `readAsText`.
mostly: 165 asks and a script of mine, since mitos has no such question. The constructor of `Code` is also reported as used by itself and by `Values`, so I left it out; I did not find out if that is the constructor or only the type.

## G12
mitos cannot answer this: it does not search text. Only what I met in lines that mitos named for other reasons:
- TS `Imports.isOtherClient` imports.ts: `/^@connectrpc\/connect($|\/)/` with version 0 or 1: a client that is not read, so holes for sends and serves. The constant `otherClients`, tested in `Imports.require` (65) and `Imports.isOtherClient` (102), decides the same for other clients; mitos does not show its text.
- TS `carries` main.ts:76: `/grpc|connectrpc/` in packages, lock files and sources: whether the repository can have gRPC at all (`Out.carries`).
- Go `describesService` main.go:991: the words `Method` and `connectrpc`: whether code can say which method serves an operation.
- Go `isFunc`/`isType` against `connect` and `connect2` in services.go (held.give, held, held.operations, connectSends, connectServes), and `usesConnect` main.go (274: whether a package is read; 803: whether a broken one counts). mitos does not show the text of these constants.
not sure: very likely incomplete.
