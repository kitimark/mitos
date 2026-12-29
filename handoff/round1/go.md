ISSUES

# Slice `go`: the reader for Go

Revision `ab4599a426faf61a95c8ead25517a8cfb4500dd0` (detached, worktree clean at the end). Files of this report:

| File | What |
|---|---|
| `go-bugs.sh` | 14 small modules whose answer is `COMPLETE` and wrong, and one control. `go-bugs.sh <mitos>` |
| `go-fields.go`, `go-clusters.txt`, `go-fields-result.txt` | who reads and writes which field (go/types), and the sums by cluster |
| `go-split.go`, `go-split.txt`, `go-split-files/`, `go-split-reader.diff` | the program that does the split, its table, its output, and the change of `Reader.lean` |
| `go-flow.lean`, `go-dump.go` | the Lean check of the solver, and what prints its facts |
| `go-closed.diff` | "an expression that is not followed is a hole", as a patch |
| `go-oracle.go` | compares the links with a real run of the program |

## In short

1. Split into 29 files of one Go package. Done by a program, and tried: same bytes for etcd, and 1,083 checks pass.
2. Do not make real Go packages now. One seam (the solver) is clean enough for it. The rest is not.
3. A Lean check of the solver works, is small and fast, and I would NOT add it. None of the 14 wrong answers that I found
   is in the solver. All are in the code that turns Go into constraints or links, and Lean cannot see that.
4. Better tools, both tried: make "not followed" a hole by default, and compare with a run of the program.

## 1. Responsibilities

Lines are of the revision. A cluster writes only what is named, by `go-fields.go`.

| Cluster | Where | Writes (state that others read) |
|---|---|---|
| load packages | `main.go:167-268` | `all pkgs dirs modules bodies descs` |
| what is broken | `main.go:287-558` | `broken` only |
| where a broken package can lose links | `main.go:624-1006` | nothing (lines only) |
| print lines, groups, places | `main.go:42-141,600-647` | `lines out` |
| names of things | `code.go:18-62`, `main.go:585,980,1003`, `values.go:1760` | nothing |
| what one body names and sends | `code.go:127-218` | `count lits kept stored dynamic` |
| calls for an extension | `code.go:82-122`, `main.go:958-993` | `lines` |
| which method an interface can be | `code.go:237-315` | `dynamic led`, `values.impls` |
| gRPC services and what is registered | `services.go:17-299` | `passes dynamic`, `service.*` |
| Connect: operations of a client (`held`) | `services.go:302-332,398-629` | its own struct only |
| Connect: sends and serves | `services.go:332-396,631-817` | `sent descs` |
| what a library can call | `library.go` | its own struct, `values.uses`, `reader.dynamic` |
| solver | `values.go:146-200` | `spot.has in out calls`, `edges todo` |
| rules of a call and of a library | `values.go:202-306,455-732,1366,1645-1665` | `hubs vars lits names aligned outside others uses` |
| facts about types | `values.go:308-520,592-612,664-702` | `holding full scanned names` |
| walk over Go syntax | `values.go:704-1364` | `info around within results made sites clients uses` |
| links from places | `values.go:1385-1643` | nothing (lines only) |
| code that does not compile, for functions as values | `values.go:1639-1816` | nothing (lines, and edges by `add`) |

**Seams.** Good ones: solver (nobody else writes `has`, `in`, `out`, `calls`, `edges`, `todo`), `held`, broken, library, printing.
`values.info`, `within`, `results`, `made`, `sites` are written by the walk (and set up once in `functions`). `around` is
too, and `library` reads it. The knot is `values.uses` (written by walk, rules, library) and `reader.dynamic` (written by
four clusters, and read as a work list). These two are why real packages would need wide interfaces.

Function cycles between clusters: solver <-> rules (`solve` calls `join`), grpc <-> connect (`registrations` calls
`connectServes`, that calls `called`), links <-> lost. In one package that is no problem.

**IO mixed with decisions:** `speaksGrpc`, `files`/`spelled`, `knowsImports`, `dependencies`, `main`. All but `main` are small already.
In `main` the merge of modules (which line is printed twice, who is "only called") is a decision: pull it out as
`merge(modules []result) []line`.

## 2. Provability

### Which decisions make an answer wrong, ranked

| # | Decision | Where | Today | Best tool |
|---|---|---|---|---|
| 1 | an expression or builtin that holds a function and is not known | `values.go:733`, `:1090` | silently nothing. Wrong in 3 cases | hole by default (tried) |
| 2 | which types fit an interface | `code.go:237-315` | wrong in 2 cases | run oracle, cases |
| 3 | who serves, who sends | `services.go`, `code.go:198-216` | wrong in 5 cases | hole by default, cases |
| 4 | who is in the group "kept as values" | `code.go:165-176`, `main.go:1046-1066` | wrong in 1 case | cases |
| 5 | holes of a broken package | `main.go:799`, `values.go:1666` | checked well by `GoBroken` (each lost link is under a hole) | keep `GoBroken` |
| 6 | solver | `values.go:146-275` | no mistake found | Lean check possible |

### The solver, worked out

**Constraints** (numbers for places and functions):
`e a b`: all in `b` is in `a`. `f n params / results`. `c p args / results`: a call of what is in `p`. `g p who`, with a table
`w who f edges`: a library can call what is in `p`. So each of `join`, `give` and `loseParams` is one thing, a **door**: "if `f` arrives at
`p`, then the edges `fires f` hold too". `hub` only makes places and edges. Its choice of which types fit needs go/types and stays in Go.

**Certificate:** for each place, the functions that it can hold (`spot.has`).

**Check:** each function is in itself, and for each edge (written, or opened by a member at a door) the source is a subset of the target.

**Theorems**, in `go-flow.lean`, no `sorry`, standard axioms, compiled with `lake --dir cli env lean`. The file has 136 lines that are not empty: about 80 for
the definitions and 5 theorems, the rest reads facts and runs. Proof text is about 30 lines.

```lean
inductive Has (S : System) : Node → Node → Prop            -- the least solution
theorem has_of_closed (h : S.closed m = true) (r : Has S n f) : f ∈ m.at_ n
theorem part_true (h : S.closed m = true) (g : Groups) (unit) (name) :
    (S.part m unit name).True g (S.world name)              -- `Mitos.Part.True`, the sentence that is trusted today
theorem reach_of_has (r : Has S n f) :
    Reach ⟨[⟨"code", "can-be", false, "code"⟩], _⟩ (S.world name) [⟨"code", name n⟩] ⟨"code", name f⟩
```

**On real code.** One run each:

| | nodes | functions | edges | calls | members | facts | reader's output |
|---|---|---|---|---|---|---|---|
| `cli/examples/shop` | 28 | 15 | 13 | 4 | 9 | 0.5 KB | 23 KB |
| `eval/.../status/repos`, 3 modules | 65 | 38 | 24 | 6 | 15 | 1.2 KB | 21 KB |
| etcd v3.6.5, 12 modules | 19,791 | 9,038 | 17,390 | 2,934 | 25,775 | 546 KB | 7.8 MB |
| of it, the largest module (`tests`) | 4,863 | 2,155 | 4,475 | 708 | 7,039 | | |

The reader takes 21 s on etcd, and its solver under 10 ms of that. The compiled Lean check takes 51 ms for all 12 modules, and says
`closed true` for each. If I empty one place of the claim, it says false. So the solver is right on etcd, checked by something else than itself.

**Worth it? No, not now.** It would take about 200 lines of Lean and 80 lines of Go, and a second kind of output. It would remove from trust
about 120 lines (`add`, `solve`, `called`, `join`, `give`), and `links`' walk over places without a name if Lean did that too. What stays trusted: all of
`of`, `call`, `flow`, `builtin`, `ranges`, `receiver`, `hub` and `fits`, `methods`, `strangers`, `implementations`, and go/types. That is where all the mistakes
were. A Go test that compares `solve` with a naive loop buys nearly the same. If it is ever done: `bind` and the table `w` have to
fail the check for a function that they do not know (the prototype gives no edges there), and calls for an extension need a rule of their own (`values.go:241`).

If Lean should check something of this reader, the cheap place is the `.True` of the *output*, not the solver: a shape such as "each function
value that is not followed is a hole" can only be said in Go.

### Better tool 1: not followed means a hole (`go-closed.diff`, 40 lines)

`of` ends with `return nil` for whatever it does not know. With a hole there, `new(f)` and a method of an embedded function type become
`OPEN`. **On etcd, shop and status the output does not change by one line**, so it costs no answer there. It does not help
where the value leaves the walk first (`panic`, struct type in `any`), nor for interfaces.

### Better tool 2: compare with a run (`go-oracle.go`, about 180 lines)

It puts a line at the start of each function, runs the program, and asks for each pair on a stack whether the links lead there. On my module of
mistakes: 78 pairs, 22 without a link, with no expectation written by hand. All cases of `Values.lean` could be
run this way, if each has a `main`. It says nothing about code that does not run.

## 3. Split

One package, flat. Go does not care, the diff is a pure move, and `Reader.lean` needs only the longer list. This is the output of `go-split.go`:

| File | Lines | Responsibility |
|---|---|---|
| `main.go` | 109 | the modules of a repository, one after another |
| `module.go` | 127 | one module: the state, and the order of the steps |
| `out.go` | 111 | what is printed: lines, groups, places |
| `load.go` | 80 | what to parse, and of which dependency |
| `names.go` | 122 | the name of each thing |
| `syntax.go` | 175 | questions about Go syntax and types, without state |
| `code.go` | 119 | what a body names and sends |
| `calls.go` | 73 | calls for an extension |
| `implementations.go` | 68 | which method an interface can be |
| `broken.go` | 311 | which packages are not read whole |
| `brokenends.go` | 199 | which names such a package can touch |
| `brokenholes.go` | 138 | its holes |
| `grpc.go` | 148 | the services of gRPC |
| `registrations.go` | 123 | what is registered for them |
| `held.go` | 267 | for which operation a client of Connect is |
| `connect.go` | 216 | what sends and serves with Connect |
| `library.go` | 288 | which methods a library can call |
| `handover.go` | 226 | where a value is given to one |
| `values.go` | 158 | the state for functions as values, and the order of the steps |
| `flow.go` | 135 | places and edges, and the solver |
| `holds.go` | 235 | which types hold a function, and which fit |
| `places.go` | 215 | the place of a parameter, a field, a type |
| `rules.go` | 213 | what a call and a library let flow |
| `expressions.go` | 253 | what an expression can be |
| `valuecalls.go` | 143 | one call |
| `statements.go` | 218 | one declaration |
| `links.go` | 124 | links from places |
| `sites.go` | 98 | calls that do not name their function |
| `lost.go` | 179 | the same, for code that does not compile |

I would NOT split further: `findBroken` with `note` and `isInvalid` (`broken.go`) is one argument about what the type checker does not say.
`held.go` is one small analysis. `links` (116 lines) shares `seen`, `todo` and `parts` between its closures. The long comments at the top of
`values.go` and `library.go` have to stay with `flow.go` and `library.go`. The tool does that.

`Reader.lean` grows to 31 `include_str` rows for Go. One small `include_dir%` elaborator (list a folder, sort, embed) would remove this list for all
three readers. `input_dir` hashes the folder also when a file is new, so a rebuild happens (`Lake/Build/Common.lean:828`).

**Real packages.** They need: subfolders in `source`. `include_str` and `input_dir` take them (`walkDir`). `built` does not: `IO.FS.writeFile (own / f)`
(`Reader.lean:120`) fails with "no such file or directory" for `flow/flow.go`, tried. So one `createDirAll (own / f).parent`. `go build .` and the import path
`mitos.dev/readers/go/flow` work as they are. The one package that I would make, and only if someone wants to test the solver alone:

```go
package flow // no go/types
type Spot struct { ... }        // Has, In
func (g *Graph) Add(to, from *Spot, at token.Pos); Both; Called(place *Spot, c *Call)
func (g *Graph) Solve(arrive func(place, f *Spot))   // rules.go: join, give, loseParams
```

`syntax.go` and `held.go` could follow. The others share `reader` and gain nothing from a border.

## 4. Order

| PR | What | How to show that nothing changed | Conflicts |
|---|---|---|---|
| 1 | the split, by `go-split.go`. No line edited | sorted and unsorted output of old and new reader are the same (done: etcd, etcd with an error in it, etcd with wanted calls, shop, status, my module), and `Values GoBroken Library Grpc Connect Contract` | high with #1797 and #1804, for a day: both edit `main.go` or `values.go`. Land it right after #1797, and run the tool again on the new head. It takes a second. `git log --follow` loses the files, `git blame -C` does not |
| 2 | `include_dir%` in `Reader.lean` | the embedded texts are the same (`#guard`) | the `readers` slice |
| 3 | not followed is a hole (`go-closed.diff`), with the cases `new` and "embedded function type" | output for etcd is the same | #1804 (`receiver`, `of`) |
| 4 | gRPC: a service, a registration or an `Invoke` that is not followed is a hole. Bugs 1-5 | cases in `Grpc.lean` | low |
| 5 | `can-be` for struct types without a name, and for constraints. Bugs 6, 7 | cases in `Values.lean` | low |
| 6 | bugs 8-14 that somebody meets | cases | #1804 |
| 7 | optional: the run oracle as a suite | | none |

By the rule "try first, harden later", 4-6 are the owner's choice: no real repository is known where they happen. I would take 3 and 4, since they are cheap.

## 5. Proved bugs

`go-bugs.sh cli/.lake/build/bin/mitos`, on a clean build of the revision. Each says `COMPLETE` and lacks something that Go does. The control says `OPEN`.

| # | Case | Cause |
|---|---|---|
| 1 | **A server is registered through a method of an interface**: `a.Register(T{})`, `a` of type `App`. Nothing serves the operation | `services.go:196` looks up `passes` by the method of the interface, and it is kept under the one of the type. The search for stored functions (`:204`) sees a call and says nothing |
| 2 | `Methods: ms` where `ms` is a variable | `services.go:73-76` `continue` without a hole |
| 3 | `reg := s.RegisterService; reg(&D, T{})` | `services.go:180` leaves for a call without a name, and `:221` knows only functions in `passes` |
| 4 | **A connection behind a type of the project**: `Conn.Invoke(ctx, "/m.S/Check", …)` that passes on to `grpc.ClientConn`. No `sends` | `code.go:200` wants the package grpc, and `:212` says that the caller has sent it already |
| 5 | The same with an interface of the project | the same, and `values.go:1547` skips a site that names a function |
| 6 | **`struct{ getter; putter }{}` as an interface with both methods** | `code.go:247` takes only types with a name |
| 7 | **A constraint with types**: `interface{ ~int; Value() }`, or `A | B; Value()` | `code.go:310` asks whether `*T` implements it, and `*T` is not in the set of types |
| 8 | A method of a function type that a struct embeds: `struct{ H }`, `w.Serve()` | `values.go:827` passes `w`, which holds no function |
| 9 | The same behind an interface | `flows`, `values.go:847`: the struct holds no function, so nothing goes to `any.(H)` |
| 10 | `new(f)`, Go 1.26 | `values.go:1101` knows only `append` and `copy` |
| 11 | `panic(f)` and `recover().(func())()` | the same. Also no link from `panic(err)` to `Error` |
| 12 | `x.(struct{ f func() }).f()` | an assertion to a struct type is not joined with what became `any` |
| 13 | `func Tick() { Sched(Tick) }`, `Sched` calls by reflection: `--back` of `Tick` | `code.go:165` `o == owner` comes before `stored` is set, so `Tick` counts as "only called" and is not in the group of the hole. Another function in its place gives `OPEN` |
| 14 | `main` does not lead to `init`, of its own package or of an import | no link, and neither README names it as a limit. The reader for TypeScript has this link |

A real gRPC library was not used here: each module has a small stand-in, as in `GoBroken.lean`. The code paths ask only for the package path and names.

**Suspected, not proved:** `holds` keeps `false` for a type that it met in a cycle, so for types such as `type R map[chan func()]V; type V []R` the answer can depend on
which one is asked first (`values.go:323`).

**No bug, but worth a look:** what a group means is written three times: `group`/`last`/`folderOf` in Go, `Found.inside`/`inFolder`/`lastPart` in `Found.lean`, and again in
`GoBroken.lean:38-60`. `GoBroken` compares the first with the third, and the program with both ends of each link. Keep that.
