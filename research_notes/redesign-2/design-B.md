# Design B: Mitos as a compiler, where that pays

Marks: [M] measured in the reports or here, [C] compiled by Lean here, [I] inferred, [G] guess. Lean files: `Given.lean`, `Exact.lean`, `Raw.lean` in this folder, all built by `check.sh`.

## 1. The shape

1. A **reader** (front end) gives facts for one **unit**: a Go package, a `tsconfig.json`, a module of Lean. It never decides what another unit does.
2. Each front end enters at the level that it can honestly give. **Go gives raw facts** (types with methods, interfaces, moves of functions). **TypeScript and Lean give finished links**, each with the rule that made it.
3. The **join** is pure Lean: all units in, `List Part` out, plus the rule of each link and the assumptions. For TypeScript and Lean it only puts lists together.
4. The **core does not change**. `Part`, `Ledger`, `Answer` and their theorems stay as they are (`cli/Mitos/Ledger.lean:76`, `Answer.lean:39`). It is asked up to three times instead of once.
5. The **answer** says two things apart: can names be missing, can names be wrong. Then what to do next.
6. State has one owner. The reader owns "which units do I read again". `mitos` owns the stored facts and the list of units. The join and the answer own nothing, they can always be made again.
7. Trusted: the type checkers, the step from syntax to facts, the written rows about libraries. The solver is not trusted, its result is checked.
8. Proved: join rule "fits", the flow after a check, the walk, what "none missing" means with named assumptions.
9. A fact older than its text is still used, and says so. This one rule covers broken Go, Lean that is not built, and a slow TypeScript reader.
10. It does not make the readers right. It makes what they do not know visible, with a place.

**Where the compiler shape pays, and where not**

| | Go | TypeScript | Lean |
|---|---|---|---|
| Join over plain data | **Yes.** Method sets and signatures are strings to compare. All `can-be` pairs of Argo CD take 8 to 12 ms in Lean [M, data-2] | **No.** "Fits" is `isTypeAssignableTo`, which is the checker itself. The checker is 26.7 of 51.5 s on Renovate [M] | **No.** The term already names what it uses. There is nothing to join |
| Reading by unit | **Yes.** 0.10 to 1.04 s after a body against 1.8 to 7.9 s [M] | **Not yet.** One edit reaches about 80% by imports, and an unchanged signature is not enough [M] | Possible (3 of 155 modules changed in the median commit [M]), but no wait was measured, so nothing is done |
| Rules in one place, with a reason for each link | Yes | Only the label `by` | Only the label `by` |

## 2. The data

### What a unit is, in Lean (`Raw.lean`, [C], shortened)
```lean
inductive By where | written | fits | flows | decided | row | nameOnly | general | interceptor | onlyTests | person
inductive Certainty where | written | fits | loose
def By.certainty : By → Certainty      -- the only place where a rule gets its weight

structure Asked where                  -- one question of the reader to the machine, and the hash of what it got
  kind : String                        -- "file", "folder", "command", "variable". "Not there" has the hash 0
  what : String
  hash : UInt64
inductive Age where | now | old (why : String) (changed : List String)
inductive Kind where | gap | assumption
structure Doubt where hole : Hole; kind : Kind; at_ : String     -- `Hole` is the one of today

structure Raw where
  unit : String;  who : String;  read : List String
  asked : Array Asked;  age : Age;  imports : List String
  links : List (Link × By);  doubts : List Doubt
  types : List Ty;  asks : List Ask;  moves : Moves               -- only Go
structure Joined where parts : List Part;  by_ : HashMap Link By;  assumed : List Hole
```
- A **fact** is a row of `types`, `asks` or `moves`. `Ty` and `Ask` are those of `CanBe.lean`. `Moves` becomes `Flow.Facts` when the join gives numbers to the names.
- A **link** is today's `Link`. The rule is beside it and not in it, because `Part.True` compares links, and what is true in the code does not depend on who found it.
- A **gap** is a place where a link can be missing. It weakens the answer.
- An **assumption** covers names in the same way, but a written sentence speaks for it: "`sort` calls only Len, Less and Swap", "Lean can use an instance without a trace", "what goes into a channel is not followed". It does not weaken the answer. The answer names it if it matters.
- **Rows about libraries** (`Row`: function, parameter, methods that it calls, whether it keeps the value) are data in one file. Each row has a small program that is run. No row and a type of the project that fits: gap.

### What a reader writes (one format for all)
Little-endian varints. Text only in the string table, a row has numbers.
```
"mts1"  version:1  reader:1  unused:2  length:4  check:4       header; any other version: read the unit again
strings  n, then n × (length, utf-8)                            not utf-8: the writer stops
rows     tag:1, count, then the rows
  1 unit     name who age why              7 imports  unit
  2 asked    kind what hash:8              8 type     key flags n × (method signature function)
  3 name     relation name file first last 9 ask      name method flags n × (method signature)
  4 link     relation from to by file line 10 hold    place function by line
  5 doubt    kind relation end end by why file line   11 copy  to from by line
  6 end      n × (field, list)             12 call    place args results around file line
                                           13 fn      function params results shared
```
An `end` (today: group) has no name, only its row number in its own unit. Two units cannot describe one twice. An unknown tag is an error. The format is the table of data-1: 5.5 times smaller and 9 times faster to load than JSON [M], and its round trip, a cut file and a changed byte are proved there. I did not compile that proof again. `mitos facts <name>` prints the rows behind an answer as JSON lines.

### What goes away
JSON as the store, `Besides`, `env` with its `find … cksum`, `foldersIn`, `outside`, `hashes` (`cli/Cli/Reader.lean:21-26, 86-88, 113, 128, 187-224`), the tree of Git as a key (`:275`), the line `apart` (`Cli/Found/Line.lean:29`) and `Cli/Apart.lean`, the words `COMPLETE` and `OPEN`, `read: true` as a constant (`readers/go/main.go:95`), named groups. After step 6 in Go: `flow.go:105 solve`, `links.go`, most of `rules.go`, and the pairs in `implementations.go:61`.

## 3. The boundaries

```lean
structure Modules where                                            -- [C], signatures only
  join  : List Row → List Raw → Joined                             -- pure
  fresh : (root reader : String) → IO (List Raw × List String)     -- facts that hold, units to read again
  read  : (root reader : String) → (again : List String) → IO (List Raw)
  say   : Joined → State → (back : Bool) → (limit : Nat) → String × Lean.Json      -- pure
```

| Module | May know | Must not know | State of the step |
|---|---|---|---|
| Reader | its language, one unit, the declared types of imports | bodies of other units, what fits what (Go), libraries by name | tested: small programs that are run, `mitos-coverage` |
| `Store` | hashes, files | languages, links | tested. A missing part means "read again", never "no links" |
| `Fits` | types and signatures as numbers | Go | **proved, both directions** |
| `Flow` + solver | places, moves | Go | solver not trusted, **its result is checked and then exact** |
| `Join` | rows, units | syntax, words | each rule by itself proved or tested, see below |
| Core | names, links, holes | rules | proved today, unchanged |
| `Say` | all of the above | – | tested |

**Theorems that carry the design** (all [C], axioms `propext, Classical.choice, Quot.sound`, no `sorry`)
```lean
-- Given.lean. "none missing, if ...": what the answer lacks, the code lacks, unless a true link is under an assumption that it names.
theorem none_missing (a : Answer G q starts) (hc : a.complete = true) {as : List Hole} {W : World}
  (hs : Spoken G.ledger as a.rels W) (hn : ∀ h ∈ assumed a as, ∀ l, W l → h.covers G.ledger.inGroup l = false)
  {t : State} (ht : t ∉ a.states) : ¬ Reach q W starts t
-- Given.lean. A name is in the group "written" exactly if a way of only such links leads there.
theorem group_iff (a : Answer (.of (only L keep)) q starts) : t ∈ a.states ↔ Reach q (fun l => l ∈ L.links ∧ keep l = true) starts t
-- Raw.lean. The `can-be` links are exactly the fitting methods. So this part is true in the sense of `Ledger.lean`.
theorem fitPart_iff : l ∈ (fitPart ts qs name).links ↔ FitWorld ts qs name l
-- Exact.lean. After two checks the solution has what some run of the facts calls, no more and no less. Until now only "no less".
theorem solution_exact (hc : check F S = true) (hg : grounded F S R = true) (hk : F.calls[c]? = some k) :
  f ∈ S.at k.fn ↔ ∃ s : State Nat, Runs F id s ∧ (c, f) ∈ s.made
-- Exact.lean. "What has to have the same signature", also through a result, a list, or an interface that nobody calls (#1958).
theorem together_iff (hc …) (hg …) : g ∈ together S fit f ↔ Together F fit f g
-- Raw.lean. A file is told of by a reader, or its text was read and lacks the word, or there is a gap (#1896).
theorem file_silent (h : fileDoubt told has f text = none) : told f = true ∨ ∃ t, text = some t ∧ has t = false
```
`R` in `grounded` is the reason for each entry (`put`, `copy`, `bind`, `strange`). The check needs it, and the answer prints it. So "found by which rule" costs no second system.

**Programs (#1963)** need no new state in the core. The program is a part of the point (`code in cmd/p`), the wires are written once for each program, and `Query.skip` drops what a program does not import. The example of the issue gives YES with the query of today and NO with this one, and the way over an operation into the other program stays (`#guard`s in `Given.lean`) [C]. `program_keeps`: nothing gets lost if each true link of a run ends in what the program has [C].

**Not proved, and I say so in the answer:** syntax to facts; that equal strings are equal types; the rows; the rule for `takes` (`readers/go/onlycalled.go`), which keeps callers apart; the step from flow to links with names of places; one theorem over the whole join, since the join is not written. That a real program is one of the `Runs` is an assumption of Flow.lean, not a theorem.

## 4. The answer

```
<name> (<place>): <what was found, as a number>
missing: ...
wrong:   ...
<lines>
next: <a command, or a place to read>
```

| Line | Rule | Words |
|---|---|---|
| missing | no gap is hit | `none, if <who read it> is right` and, for each assumption that is hit, its sentence. At most 3, then a count |
| | 1 to 5 places are hit | `can be, at 2 places:` each with file, line of code, and why. `next: read these lines` |
| | more | `can be, at 68 places. 3 of them can have this name:` those lines. The others with `--places` |
| wrong | each name has a way of `written` links | `each step is named in the source. Conditions were not looked at` |
| | some only over `fits` | `12 of 30 rest on a type that fits. 9 of them pass lib.H.Run, where 14 types fit` |
| | some only over `loose` | `9 of 30 only through a mock that tests import` (or the other loose rules) |

- Names come in these three groups, the best first. A step over `fits` says `1 of 1 that fits` or `1 of 14`. This matters: over 300 random names, only 16% (etcd, Argo CD) and 12% (Renovate) of all names reached forward have a way of written links, but 64%, 73% and 45% of the answers have no step over a type at all [M here, `split.py`]. So a flat "can be wrong" on each wide answer would say nothing. The line has to name the one step where it gets wide.
- `NO` becomes `not by calls`, with the places on the way where data goes into a channel, a queue or a library.
- **The owner's two groups.** Group 1 is `missing: none, if ...` with `written`. It is printed as `proved from the facts`, never as `proved` alone. Behind "who read it" stands one of three texts: Go `Go's type checker (tested reader)`, TypeScript `TypeScript's types, which casts and any can make wrong`, Lean `the terms that Lean's kernel checked`.
- **Broken or old code.** The unit keeps the last facts of each declaration that now has an error, if the word of the target is still in its text. The rest of the package is read as it is. Importers use its last compiled types. The gap goes from exactly these declarations to the words in their text. If nothing old is there, today's code for broken packages runs (`broken.go`, `lost.go` and others, 905 lines), and stays until a measurement says that it can go. One assumption is added and named: `the edit changed no link of another file`.
- A wrong name gives the 3 nearest names, or `Go is here and mitos.toml does not follow it`. The exit code is 0 for each answer and 1 for an error, because nobody used 3 to decide [M, agents-2].

```json
{"of":"server/store.Memory.Find","users":[{"name":"server/orders.Server.Get","at":"server/orders/orders.go:19","by":"written","old":true}],
 "missing":{"possible":false,"places":[],"assumed":["the edit changed no link of another file"]},
 "wrong":{"written":1,"fits":0,"loose":0,"widest":null},
 "basis":{"walk":"proved","join":"proved","facts":"Go's type checker, tested reader"},"next":[{"do":"edit","at":"server/orders/orders.go:19"}]}
```

## 5. Three questions
The code is the example shop with a mail service. I ran today's release on it, the new text is by hand.

**A. `mitos ask press --to mail.Send`.** Units: the project `web` (links) and four Go packages (facts). `web` gives `press → Button.onClick` (written), `Button.onClick → cancelButton.func1` (flows), `… → OrderPage.close` (written), `close` sends `Orders/Cancel`. Go gives `mail.Send` held in the place `orders.Server.Notify`, and a call of that place in `Cancel`. The join makes `Notify → mail.Send` (flows, reason `put` at `main.go:20`). The core walks, today and then: 7 steps.
```
web/src/button.press leads to server/mail.Send in 7 steps
missing: does not matter, a way was found
wrong:   2 of 7 steps rest on a function that is put into a field. Each is the only one that is put there
  web/src/button.ts:5            b.onClick()                          → Button.onClick
  web/src/button.ts:8            onClick: () => page.close("1")       → cancelButton.func1   put there, 1 of 1
  web/src/button.ts:8                                                 → OrderPage.close
  web/src/page.ts:13             const { cancel } = ordersClient(...) → operation Orders/Cancel
  server/orders/orders.go:21     func (s *Server) Cancel              serves it
  server/orders/orders.go:23     s.Notify(r.Id)                       → Server.Notify
  server/main.go:20              Notify: mail.Send                    → mail.Send            put there, 1 of 1
```
**B. "Can I delete `Memory.Find`?" in the middle of an edit.** `Get` now has `o := s.Store.Load(r.Id)`, and `Load` does not exist. Today: `OPEN`, two or three reasons that all say "does not compile", and the right user. New: only `Server.Get` has an error. Its last facts say that it calls `Store.Find`, the word is still in line 19. The gap goes from `Server.Get` to words in its text, and each of these that fits `Find` is a user that is listed anyway. So the gap adds no user, and it is not counted. (That such a gap may be dropped for `uses` needs a small lemma, not compiled.)
```
server/store.Memory.Find (server/store/store.go:11): not free, 1 user
missing: none, if the edit changed no link of another file. server/orders does not compile (orders.go:18: s.Store.Load undefined)
wrong:   the use is from before the edit. Its word is still in the line
  server/orders/orders.go:19  Server.Get   return &ordersv1.GetResponse{Title: o.Title + s.Store.Find(r.Id)}, nil
  Store.Find has the same signature and goes with it
next: remove line 19, then ask again
```
**C. "Who uses `press`?", the only miss is an unknown form:** `export function twice(f: typeof press) {…}`. Today: `COMPLETE`, `Nothing uses web/src/button.press directly` [M here]. New: the reader has a list of forms that ends in "unknown". `typeof` in a type is not on it, but the checker still knows both names. So the doubt has both ends, and is a line to read:
```
web/src/button.press (web/src/button.ts:5): 0 users found, 1 line not understood
missing: can be, at 1 place:
  web/src/button.ts:12  twice   export function twice(f: typeof press) { … }     no rule for this form (TypeQuery)
wrong:   nothing is listed
next: read that line. Nothing else is open
```
If the form is so unknown that the reader does not count it as a place, the answer is still wrong. The walk caught 28 of 42 [M, silent-1], not all.

## 6. The issues
Each row counts by its **weakest** form. P prevented by the shape, S becomes a stated weakness, W still wrong or broken, N not touched.

| Issue | | By which part, and what is left |
|---|---|---|
| 1938 fixed argument | W | Too wide as before, and the way is even `written`. Only the general words "conditions were not looked at" |
| 1939 general interfaces | S | `By.general`: apart from the others, with the step where it gets wide |
| 1941 not built, always open | S | `Age.old` or a gap with the build command in `next`. An unbuilt file opens only if its imports get to X. That agents are told of the tool is the owner's file |
| 1942 second helper, iterator | S | `fits`, "1 of N". A finer flow can be tried under `solution_exact`, not designed here |
| 1944 lists, set members, any | W | Gaps by the list of forms. No. 35 (cast to a number) stays silent |
| 1945 language and library call | W | The same, and rows. 22, 27 and 32 stay silent |
| 1946 cannot happen, TypeScript | S | `nameOnly` if two classes only look alike |
| 1947 always OPEN, TypeScript | S | Places that can have this name come first. 23 to 68 wide holes per project have to be narrowed in the reader |
| 1954 1955 1956 checks, run | N N N | No reader and no join is part of it. They need their own small decisions |
| 1957 stale answers | P | `Asked`: the key is what the reader asked |
| 1958 same signature | P | `together_iff`; a method that calls itself is listed (`Direct.lean:109` drops it today) |
| 1959 library calls a method | S | Type parameters and elements are facts in the join (forms 1, 2), `reflect` is a gap |
| 1960 interceptors | S | A row says that gRPC runs what `UnaryInterceptor` gets before each operation of that server. Group `loose`. Without the row: a gap |
| 1961 types without a name, `??=` | S | Gaps by the list of forms (5 of 5 caught [M]), then a rule for 1 and 2 |
| 1962 users that are none | S | 1: the signature of the use is in `Ask` ([C], `#guard`). 2: `row` is no use for `uses`. 3: `nameOnly` |
| 1963 two programs | P | Programs in the point, compiled example |
| 1964 OPEN without need | S | Files that a reader asked for are read, so 1 to 3 go. 4: "only a test has this name" |
| 1965 CSLib error | P | An end has no name that can clash. Not run on CSLib |
| 1966 reading again | W | A README and the other language: gone. Go after an edit: 0.1 to 1 s. Renovate still needs 94 s and more memory than Node has; meanwhile old facts answer |
| 1805 data, not calls | S | An assumption with a place, on `NO` too |
| 1814 Go tests | S | Each line is kept. Tests become units of their own, only for `uses`; the cost is not measured |
| 1831 instance without a trace | S | An assumption. `none_missing` forces it on `NO` as on "none missing" |
| 1862 init | P | A fact `starts`, program to `init` and variables, followed from a `main`. Backward it is one line, "runs at the start of 15 programs" |
| 1896 not UTF-8 | P | `file_silent` |

**Sum: 6 prevented, 13 stated, 4 still wrong (each only in the parts named), 3 not touched.** The proofs alone prevent none of them, as proofs-1 found. It is the facts, the labels and the keys that do.

## 7. The order of work
Size [G]: S under 200 changed lines, M under 800, L more. Each step merges alone, and a stop after any step leaves a better tool.

| # | Step | Deletes | Wins | How we know | Size |
|---|---|---|---|---|---|
| 1 | **The TypeScript reader records what it asks** (files, "not there", folders, commands), and this is its key | the TypeScript `env` with `find … cksum` | 1957 no. 1 and 2. A README or a Go edit no longer costs 94 s on Renovate, 40 to 50% of the wait in Argo CD. A check costs 0.11 to 0.16 s [M] | output byte for byte the same with it [M once]; the table of data-3 as tests | S, 25 lines of recorder were tried |
| 2 | The same for Go, in the reader, also the answers of Git. Files that were read come from this list | `Besides`, `foldersIn`, `outside`, `hashes`, the tree as key | 1957 no. 3, 1964 no. 1 to 3, 1896, stale answers after `go mod download` | `strace` once as a check that nothing is missing | M |
| 3 | **Labels and words**: `by` on each line, `missing / wrong / next`, groups by three walks | `COMPLETE`, `OPEN`, `apart`, `givenText` | 1939, 1946, 1805, 1831 stated; the 9 to 31 extra operations are apart | a blind trial with the same questions as #1684, right answers and calls after the answer | M |
| 4 | Assumptions, rows for `fmt`, `sort`, gRPC; a gap where a value goes to a library without a row; programs; `starts` | the list `formats` (`library.go:39`) | 1963, 1862, 1959, 1960. From -34 to -36% reached names from a `main` [M]. Gaps in Go: two rows take away 33 of 40 (raft) and 20 of 24 (etcd), which leaves 6% and 3% of forward answers [I from silent-1] | the 19 Go misses; share of weak answers over 120 names stays under 10% | M |
| 5 | **Fits in Lean.** Go prints `type` and `ask`, the join makes `can-be`. Both run side by side first | the pairs in `implementations.go`, `having` | 1958 no. 3, 1962 no. 1 | 0 lines differ on raft, etcd, Prometheus, Argo CD, apart from generic types | M |
| 6 | **Flow in Lean**, solver plus two checks | `solve`, `links.go`, most of `rules.go` | 1958, reasons for each link, finer flow can be tried without fear | 0 lines differ, and 300 dropped entries are refused | L |
| 7 | **Go by package**, table format, old facts for broken packages | JSON as store, one key for a whole module | after a body 1.8 → about 0.1 s (etcd), 7.9 → about 1 s (Argo CD) for the reader; about 0.35 s of loading | the replay of 50 commits and 105 edits of data-2 with 0 differences; 64 edits that do not compile give the same users as after the repair | L |
| 8 | TypeScript: the list of forms, narrower far ends for the wide holes, old facts at once while it reads again | – | 1944, 1945, 1961 stated; an answer in 2 s in place of 94 | new random programs each time, 28 of 42 is the number to beat; forward answers with gaps at most 5% more (6 of 120 [M]) | L |

Steps 1 to 4 need no join in Lean and bring most rows of section 6. **After step 5 there is a decision:** if the comparison finds more than a few differences that are not repairs, step 6 stops, and the join in Go stays with only its result checked.

## 8. Rejected, and the case against

- **One raw form for all three languages.** TypeScript would have to say "fits" by names of members and would lose its checker. Lean would get steps that do nothing.
- **Each doubt as a gap.** 20 to 33% of Go answers open for nothing.
- **A field in the core's `Link` for the rule**, or a third verdict in the core. Both change each theorem and win nothing over `by_` and `assumed`.
- **The join in Go for good, only checked in Lean.** The checker has to load the same facts (27 of 32 ms on etcd are loading), so the solver beside it costs 4 to 7 ms more and a second language goes away. It is the fallback of step 5.
- **SQLite, Lean's memory image, Datalog**: C glue, crashes on damage, a big rewrite with a weak "nothing missing".
- **Mathlib and CSLib in the program**: they save one line here. CSLib's `IsSimulation` fits if "a Go program is one of the `Runs`" is ever proved for a subset. Not now.

**The strongest argument against this design.** The thing that gives it its name pays least. The proved join touches 0 of 27 issues by proof, and steps 5 and 6 write 800 to 1,200 lines of Go again in Lean. That code is good for plain calls: of the direct edges that a second analysis (VTA) finds, it lacks 0 in raft and 4 in etcd. What repairs wrong answers is in steps 1 to 4 and 8: keys, labels, rows, a list of forms. All of these work with the join of today in Go. Issues 1958 and 1962 no. 1 are new rules in the join, and could be written in Go too. The speed of step 7 was reached with a join in Go too. So a reader can say: do 1 to 4, 7 and 8, and never 5 and 6. My answer is that only a proved join lets somebody narrow the flow (1942, and 80 to 90% of names in wide answers rest on a fit) and know that nothing got lost. But that need comes later, and no session showed that an agent waited for it.

**Other weak points.** Two head lines were never tried on an agent. "The last facts of a broken package" was never tried at all, and its assumption is false after some edits: a new member in an interface changes what fits in other files. Loading raw facts for Argo CD in the table form is not measured (34 MB in `gob` against 16.3 MB of lines). Export data was 130 MB there. Three walks were not timed, and `grounded` was compiled and not timed; as written it looks things up in lists and needs hash sets. Rows about libraries are rules by hand, and each one can be wrong. The gap for a library without a row was not measured in this form.
