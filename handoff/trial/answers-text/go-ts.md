# Answers G, arm TEXT TOOLS, revision a93d300dba405e641cc7114fb6927d7907dce961
Go files are in `cli/readers/go`, TypeScript files in `cli/readers/ts`.

## G1 callers of (*reader).hole
- (*reader).names (code.go:214)
- (*reader).unloaded (main.go:1469)
- (*reader).service (services.go:65, 92)
- (*reader).registrations (services.go:189, in a closure)
- (*reader).connectServes (services.go:745, 765, 768, 773, in closures)
- (*values).calls (values.go:1576, 1595, as v.r.hole)
Six functions, 10 calls. Never used as a value. NOT callers: the local closures named `hole` in brokenHoles (main.go:842, handed to brokenRegistrations) and (*library).lostHoles (library.go:480); they call r.emit.
sure: every `.hole(` was seen, and the receivers are r or v.r.

## G2 callers of (*values).hole
- (*values).call (values.go:1025). Only this one.
sure.

## G3 reader.dynamic
Write (r.dynamic[x] = true):
- (*reader).names (code.go:171)
- (*reader).implementations (code.go:288)
- (*library).late (library.go:392)
- (*reader).register (services.go:255, 262)
- main (main.go:1554) sets the field itself, in the literal of reader. It is the only place that assigns the field; the others write into the map.
Read:
- (*reader).implementations (code.go:272, 287)
- (*values).loseAll (values.go:1733)
- (*values).strangers (values.go:2045)
sure. (Strictly each map write also loads the field.)

## G4 reached from (*values).solve (30, without itself)
- values.go, methods of values (18): add, both, field, fields, foreign, function, give, holds, hub, join, lose, loseParams, outer, param, pass, typeName, variable, who
- values.go, functions: core, fits, holder, open, place, single
- code.go: named, (*reader).name, (*reader).owner, (*reader).wanted
- main.go: (*reader).at, (*reader).emit
Direct: join, give, loseParams.
mostly: closure by hand over a table of names from awk; bodies of all of them were read.

## G5
- registrations -> (*values).hub: no. Nothing that it reaches is a method of values; it stays in methods of reader and held and plain functions.
- brokenHoles -> emit: yes, directly. (*reader).brokenHoles -> (*reader).emit (main.go:842, in its closure `hole`, which it calls itself).
mostly: the no rests on reading all bodies.

## G6
- function fits (values.go:472): fits itself (also in its closure `all`), (*values).hub (values.go:556)
- (*library).fits (library.go:148): (*library).becomes (282), (*library).asAny (336, 343), (*library).late (439)
Not users: the local bool `fits` in (*values).loseAll; the other function `fits` of implementations.ts.
sure.

## G7 who hands a function to (*reader).each
each itself only runs `visit`.
- (*reader).module (main.go:279): closure that fills r.bodies, calls no named function. (main.go:284): hands (*reader).code itself, which calls (*reader).names and (*reader).name.
- (*reader).registrations (services.go:175): function, isDesc, object, (*reader).hole, (*reader).at, and the local closure note (-> (*reader).register, (*reader).at). (services.go:205): (*reader).holeFromMethod, (*reader).at.
- (*reader).held (services.go:414): none. (services.go:421): (*held).give, object, isType, structOf, function, callee.
- (*reader).connectSends (services.go:640): (*reader).name, at, end, emit; (*held).operations; isFunc, function, callee.
- (*reader).connectServes (services.go:711): (*reader).adapted, name, named, end, at, emit, hole; (*held).paths, (*held).operations; function, isFunc, isType, callee, fieldIn.
- (*reader).functions (values.go:1861): (*values).param, (*values).function, (*values).declaration, (*reader).name.
Six functions, nine calls. Nested closures (of ast.Inspect, sends, serves, variable) are counted in.
sure.

## G8 used by nobody in cli/readers/go
None, but `main` (main.go), which Go starts. No function is used only by itself either.
mostly: each declared name has a use outside of its own body; names that are shared (fits, function, fields, named, hole, give, lose, parts, called, call, lostHoles) were looked at by receiver.

## G9 used directly by (*reader).registrations
- services.go: (*reader).connectSends, (*reader).connectServes, (*reader).held, (*reader).holeFromMethod, (*reader).register, isDesc, object
- main.go: (*reader).at, (*reader).each, (*reader).hole
- code.go: function
11. Besides: types service, registered (fields pkg, owner, service, server) and the field reader.passes. A package of its own would need all of these exported.
sure.

## G10 users of the methods of Out (out.ts)
- constructor: read (main.ts)
- get asked: Code.call (code.ts)
- isWanted: Code.asked (code.ts)
- say (private): Out.name, Out.link, Out.call, Out.hole (out.ts)
- name: Code.read (code.ts), readAsText (main.ts)
- link: Program.link (program.ts), Imports.statement (imports.ts), implementations (implementations.ts), linkBuilt (main.ts), Out.linkSubclasses (out.ts)
- call: Code.asked (code.ts)
- hole: Program.hole (program.ts), register (rpc.ts, in its closure hole), read (main.ts), Out.close (out.ts)
- unknown: Program.unknown (program.ts), linkBuilt, readAsText (main.ts), Out.close (out.ts)
- linkSubclasses: read (main.ts)
- close: read (main.ts)
- folders (private): Out.close (out.ts)
sure.

## G11 what only main.ts leads to
main.ts is the only entry (`files` in tsconfig.json), and I found no function that is unused. So taken through others, it is every function of all files of cli/readers/ts: nothing outside of what main.ts reaches leads in.
The useful smaller set, whose direct users are all in main.ts:
- main.ts: read (top level), clashes, otherExports, linkBuilt, readAsText, carries (from read)
- code.ts: Code constructor, Code.read
- implementations.ts: implementations, inheritance
- names.ts: Names constructor
- out.ts: Out constructor, Out.linkSubclasses, Out.close (and through close only: Out.folders, sorted)
- program.ts: Program constructor
- projects.ts: projectsOf, Workspace constructor, Workspace.names (getter), Workspace.program (and through these only: reading, isBundle, Workspace.source, exported, leaves)
main.ts also uses these, but others do too: posix, memberName, Names.stem, Names.inside, Names.module, lastPart, setOf, isOurs, relations, Out.name/link/hole/unknown.
mostly: the question can be read in two ways, both are given.

## G12
`nice-grpc` is only in TypeScript; Go has only Connect.
TypeScript
- imports.ts:12 `otherClients` (nice-grpc, nice-grpc-web, nice-grpc-common, @connectrpc/connect-query(-core), and others): used by Imports.require (65) and Imports.isOtherClient (102, from Imports.statement). Decides that the file uses a client that is not read, so it gets holes for sends and serves.
- imports.ts:103 Imports.isOtherClient, `@connectrpc/connect` of version 0 or 1: the same holes. Version 2 is read.
- rpc.ts:39 register: `.service`/`.rpc` counts as a registration only if it is declared in `@connectrpc/connect`.
- main.ts:76 carries, /grpc|connectrpc/ in the text of sources, package files and lock files (nice-grpc matches by `grpc`): if no file has it, Out.carries is false, and Out.hole drops all holes for sends and serves.
Go (constants connect = connectrpc.com/connect, connect2 = connectrpc.com/connect/v2, services.go:294)
- main.go:221 (*reader).speaksGrpc: import text in some file of a folder. Decides whether a dependency keeps its function bodies (parse), and (through dependency, in findBroken) whether its type errors are ignored.
- services.go:308 usesConnect: imports of a package. In module: a package outside of the repository is read too. In brokenHere: with describesService, a broken package outside counts as having links of its own.
- main.go:991 describesService: the word `connectrpc` together with `Method` in a broken package. Decides that it can say who serves an operation; for brokenRegistrations (open holes for serves and can-be) and brokenHere.
- By type or function of Connect, services.go: (*held).give 407 (values of Client and Spec are kept), (*reader).held 432 (a change of a field of Spec makes it unknown), (*held).operations 615, 629 (NewClient, Spec: which operation), (*reader).connectSends 673, 681, 683 (what is a send), (*reader).connectServes 755, 764, 767, 772, 777 (what serves, and holes for handed on handlers, SetUnknownHandler and changed Method).
Outside of the two readers: cli/Cli/Reader.lean:52 has the same `grpc|connectrpc` (`meets` of the reader) and must stay in step with carries.
sure for the places, mostly for the decisions.
