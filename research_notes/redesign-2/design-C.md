# Mitos, from the answer back

Marks: [M] measured by me today, [E file] from the evidence, [C] compiled by me, [G] guess. My numbers are one run each. Code is at `e12955e5`, paths are below `cli/`. `mitos` was run in the build of `252c05b`, whose `Mitos/` is the same.

## 1. The shape
1. An answer has at most four parts: the names in groups by how sure they are, **what can be missing**, **what can be wrong**, and what to do next.
2. A reader says three things: a **link** (rule that found it, place), a **gap** (a link can be missing here, by which rule), and a **mention** (this written word is that name).
3. A **rule book** in Lean has one sentence for each rule. A rule makes links of one grade (`written`, `fits`, `wide`), or it `opens` an answer, or it is a written assumption: `unless`.
4. A gap by an `unless` rule does not open an answer. The answer cites its sentence: "none missing, unless a library calls more than its parameter names (a.go:12)".
5. The proved core walks as today. New theorem: what an answer lacks, the code lacks, **unless a sentence that it prints is false** [C]. A second walk over fewer links gives the groups [C].
6. `uses` does not trust the rules for words that are written: each place of the word in the current text is a use, another thing, plain text, or an open line.
7. State: the working copy has the code. A reader owns its parts on disk, one for each unit. The rule book owns all sentences. `mitos.toml` owns wires and hand links. An answer owns nothing and is not kept.
8. Trusted: the type checker of each language, and that a reader makes a link or a gap at each place that it knows. For Lean the kernel's terms and Lean's own index take the place of a type checker.
9. Assumed, and said so in each answer that needs it: the `unless` sentences. Tested: readers, printing. Proved: walk, words of the head, groups, no dropped link without a gap.
10. Goes away: free text reasons, `read: true`, `apart`, `note`, `COMPLETE`/`OPEN`, exit code 3, three printers.

**Why this start.** Agents ask who uses X, which entry points run X, whether X can go, and for the code [E agents-1]. `COMPLETE` and `OPEN` did not steer them: a search followed 13 of 21 and 10 of 12 of these answers. Of 74 logged answers, 2 of 35 `COMPLETE` and at most 1 of 33 `OPEN` lacked something that mattered, while extra names cost 9 to 31 wrong operations per question set, under a word that says nothing about them [E agents-1].

### What each question needs from an answer, and which data carries it
| Question | The answer must say | Data |
|---|---|---|
| Who uses X, can X go | each line that names it, tests apart, text apart; who needs it only because a type fits | mentions, links by grade |
| Which entry points run X | names in groups, one way for each group | links by grade, the walk |
| Does A lead to B | the way with code lines, or what the "no" leaves out | links, gaps on the walk |
| Which checks | commands, and the scripts that were not followed | gaps by the rule `ci.*` |
| Show X | text, place, counts of users | names with first and last line |

No question needs: a table of places and copies (`Flow`), the reason of a fact as a tree, or a proof of the solver. They are left out (section 8).

## 2. The data
Types: `C/Types.lean` [C]. In the core, `Mitos.Link` and `Mitos.Hole` (`Mitos/Ledger.lean:29`, `:61`) each get a rule.

```lean
structure Link where rel : String; src : Name; dst : Name; at_ : Place; by_ : RuleId
structure Gap where                    -- today's Hole
  rel : String; src : Region := .any; dst : Region := .any; at_ : Place; by_ : RuleId
  detail : String := ""                -- only what differs from place to place: "undefined: x"
inductive Means where | name (n : Name) | other | unknown
structure Mention where at_ : Place; word : String; means : Means; inside : Name; test : Bool := false
structure FileRead where path : String; hash : UInt64; compiles : Bool := true
structure Part where
  unit : String; basis : String; files : List FileRead; rels : List String
  links : List Link := []; gaps : List Gap := []; mentions : List Mention := []

inductive Grade where | written | fits | wide
inductive Effect where | finds (g : Grade) | unless | opens
structure Rule where id : String; says : String; effect : Effect; next : String := ""; broke : List String := []
```

- **An assumption is a gap with a sentence.** It has two ends as a hole has, so it is cited only where a walk meets it. No second mechanism is needed.
- **`opens` or `unless`?** `opens`: something at this one place is not known, and a look at it settles that. `unless`: a sentence about a library or the language, the same at each place, that a person checks once. A sentence that is false now and then stays `unless`, and `broke` says where. `mitos why <rule>` prints sentence, failures and tests.
- **Who found it, by which rule** is `by_` plus `basis` of the part. A rule that the book lacks is an error, as an unknown field is today (`Cli/Found/Line.lean`).
- **`wide` is counted and not guessed.** The core makes a `fits` link `wide` if its source leads to more than 10 types. In Prometheus 135 of 809 such sources have 66% of all `can-be` links, in etcd 19 of 1,221 have 26% [M]. A reader says `wide` itself for a test double, an interceptor, a match by name alone (generic Go types) or by form alone (TypeScript).
- **`files` replaces `read`.** Both readers print `read: true` for each unit whatever happened (`readers/go/main.go:101`, `readers/ts/main.ts:137`). Now Mitos compares `files` with Git's list. A source file that no part has is a gap by `file.unread`.

First rows of the book:

| Rule | Effect | Sentence, or next step | Broke |
|---|---|---|---|
| `go.names`, `ts.names`, `lean.kernel` | `written` | the code names it | |
| `go.fits`, `ts.declared`, `go.put` | `fits` | a type that fits, or a function that is stored there | |
| `go.fits-name`, `ts.fits-form`, `go.double`, `grpc.through` | `wide` | only its name or its form fits; a type for tests; an interceptor that gets each handler | 1962, 1946 |
| `go.library` | `unless` | a library calls more than the methods that its parameter names, such as `Len`, `Less` and `Swap` for `sort` | 1959 |
| `go.library-keeps` | `unless` | a library keeps it and calls it later | |
| `go.start` | `unless` | what Go runs before `main` does it | 1862 |
| `go.data` | `unless` | what is sent on a channel, or given to a log, a queue or a database, leads on | 1805 |
| `grpc.around` | `unless` | an interceptor or a stats handler does it | 1960 |
| `ts.any` | `unless` | one of these calls of an unknown value leads here | 1947 |
| `ts.unnamed` | `unless` | a function in a list, or behind a type without a name, is called there | 1944, 1961 |
| `ts.language` | `unless` | the language or a library calls a method by itself | 1945 |
| `lean.no-trace` | `unless` | Lean takes the instance or the `simp` theorem without a trace | 1831 |
| `go.form`, `ts.form` | `opens` | read {at}: Mitos has no rule for this syntax | |
| `code.changed` | `opens` | read {at}: this declaration does not compile now | |
| `file.unread` | `opens` | read {at}, or build it with {command} | 1896, 1941 |
| `ci.unknown` | `opens` | read {at}: this command of CI is not understood | 1954 |

**On disk**: one file for each unit, the hand-written table of `data-1` with a proved round trip, 5.5 times smaller and 9 times faster to load than JSON.
```
header  version 1 · reader and its version · unit · basis · relations
strings names, paths, rule ids, details          (each part has its own)
files   path · hash · compiles
names   name · file · first and last line · flags (registered, test)
links   rel · rule · from · to · path · line     (each line of a use, not only the first)
gaps    rel · rule · end · end · path · line · detail
words   for each file: line step · name, or "unknown" · declaration around it
end     length · hash
```
`words` is read only for `uses`. Its cost [M]: etcd `server` with tests has 17,191 mentions in 0.05 MB. That is without the declaration around them, and words that are `other` need no row, since a file that was read counts as `other` where nothing is said.

## 3. The boundaries
| Module | Signature | It may know |
|---|---|---|
| Reader | `reader <root> <store> <unit>...` writes parts, prints the questions that it asked the disk with the answers | its language, the rule ids. Not the question |
| `Cli/RuleBook.lean` | `book : List Rule`, `Rule.of : RuleId → Except String Rule` | the only place for sentences |
| `Cli/Store.lean` | `load : Reader → IO (List Part)`; a missing part is read again and is never "no links" | keys and files. Not what a link means |
| `Mitos/` | `ask : (G : Graph) → (q : Query) → List State → Option (Answer G q starts)`, unchanged (`Mitos/Find.lean:37`) | names, relations, regions. No language |
| `Mitos/Missing.lean` | `missing (opens : Hole → Bool) (a : Answer G q starts) : Missing`; `only (G : Graph) (keep : Link → Bool) : Graph` | what a rule does, not its text |
| `Cli/Written.lean` | `fate (ms : List Mention) (alike : List Name) (h : Hit) : Fate` | words and lines |
| `Cli/Reply.lean` (new content) | `Reply.text : Reply → String`, `Reply.json : Reply → Json` for `uses`, `ask` and `ask --to` | all of an answer, nothing of the graph |

**Proved** [C], in `C/Unless.lean` (standard axioms, no `sorry`, 0.9 s), over today's `Answer`:
```lean
/-- Trusted, for each part. A place or a rule is no part of the truth. -/
def Part.Told (g : Groups) (p : Part) (S : Says) : Prop :=
  ∀ l, S.world l → l.rel ∈ p.read → Has p.links l ∨ ∃ h ∈ p.holes, h.covers g l = true
/-- The sentence of a gap holds: it hides no link. -/
def Idle (L : Ledger) (S : Says) (h : Hole) : Prop := ∀ l, S.world l → h.covers L.inGroup l = true → Has L.links l

theorem missing_none (hm : missing opens a = .none) (S : String → Says)
    (ht : ∀ p ∈ a.given, p.Told G.ledger.inGroup (S p.unit)) (h : t ∉ a.states) : ¬ Reach q (Code G S) starts t
theorem missing_unless (hm : missing opens a = .unless gs) (S : String → Says)
    (ht : ∀ p ∈ a.given, p.Told G.ledger.inGroup (S p.unit)) (hi : ∀ g ∈ gs, ∀ u ∈ G.ledger.units, Idle G.ledger (S u) g)
    (h : t ∉ a.states) : ¬ Reach q (Code G S) starts t
theorem told_drop (h : p.Told g S) (keep : Link → Bool) (new : List Hole)
    (hn : ∀ l ∈ p.links, keep l = false → ∃ o ∈ new, o.covers g l = true) :
    ({ p with links := p.links.filter keep, holes := new ++ p.holes } : Part).Told g S
theorem sure (b : Answer (only G keep) q starts) (hW : ∀ l ∈ G.ledger.links, keep l = true → W l) (h : t ∈ b.states) : Reach q W starts t
theorem only_through (b : Answer (only G keep) q starts) (h : t ∉ b.states) :
    ¬ Reach q (fun l => l ∈ G.ledger.links ∧ keep l = true) starts t
theorem skip_safe (out : State → Bool) (h : ∀ t, Reach q W starts t → out t = false) :
    Reach { q with skip := fun s => q.skip s || out s } W starts t ↔ Reach q W starts t
```
- `missing_unless` asks for the printed sentences and no other. `told_drop` is the rule for each narrower answer: a link goes only if a gap takes its place. `skip_safe` is for 1963.
- The file also has form 1 of 1959 as a ledger: the head is `none, unless [go.lib-any]`, the part is `Told` for a code in which the library calls `String`, and the sentence is then false. So the statements are not empty.
- `fate_other` [C]: a hit is passed over only if the type checker said for that word on that line that it is something else.
- `canBe_iff` and `Flow.lean` compiled again here [C]. `canBe_iff` is used in step 8.

**Tested**: a rule finds what it says (`mitos-coverage`, and generated programs with a new seed each time); writers equal the proved `encode`; groups on real projects. **Assumed**: types are equal if their texts are equal, the `unless` sentences, and that Git lists the files.

**Not in Lean**: the sentence in words and the region of its gap are two things. Lean uses the region: "no link is missing from here to there". If the region is too wide, it also takes in a miss with another cause, and the printed words name the wrong one. So a gap names its far end, such as "methods of the type that goes to `sort`", and not `any`.

## 4. The answer
**The words.** The first line is the result. The next two are always there, except `missing` for a yes and `wrong` where no name is listed.

| `missing` | Rule that picks it |
|---|---|
| `missing: none by the facts` | no gap was met: `missing_none` |
| `missing: none, unless <sentence> (<nearest place>, and n more)` | only `unless` gaps: `missing_unless`. One line for each rule, so at most as many as there are rules, and not 110 reasons |
| `missing: can be, at <places>` and `next: <command or lines to read>` | a gap opens. Those come first, then the `unless` lines |

| `wrong` | Rule |
|---|---|
| `wrong: no, the code names each step` | all names are in the walk over `written` links |
| `wrong: n of m only because a type or a stored function fits` | they need `fits` |
| `wrong: likely for some of these n, only through <source>, one of <k> types` | they need `wide` |

- A yes says `yes, the code has this way. Its conditions are not checked` (1938). A no is `no`, `no, unless ...` or `not known`. **The word "proved" is not printed.** `basis:` says what is true for each language: `Go's type checker, no tests of Go in the walk; walk proved, reader tested`, `TypeScript's types, which a cast can break`, `Lean's kernel`.
- The owner's two groups: "by the facts" is an answer with `none by the facts` and `the code names each step`. All else is "possibly wrong", with the reason and the next step in the same place.
- Exit code 0 for each answer, 1 for an error. Nobody decided by code 3, and it looks like a crash [E agents-2]. `rules` keeps its codes, since CI reads them.
- Several names in one call. A name that is not found gives the 3 nearest, or says "Go is here, and mitos.toml does not follow it".
- `uses` prints at most 25 lines and `ask` at most 30, groups `written` first, and of a `wide` group only the count, the source and 3 names.

```json
{"asked":"server/mail.Send","word":"list",
 "missing":{"open":[],"unless":[{"rule":"go.library-keeps","says":"...","at":["a.go:12"],"count":3,"next":"mitos why go.library-keeps"}]},
 "groups":[{"grade":"fits","through":"","count":1,"rows":[{"name":"...","at":"server/main.go:20","code":"..."}]}],
 "tests":[],"text":[],"basis":["..."],"next":[]}
```

**Broken code.** Two sources, by question:
- `uses`: mentions come from the code as it is now. Go's checker goes on after an error. On raft with an unknown name in a body, all 3,759 hits but the 6 of an unread file were still explained; with half a statement 36 lines were left, with a missing central type 667 [M]. Only the left lines that have the word open the answer.
- `ask`: a declaration whose text did not change keeps its links of the last time that it compiled. One that changed gives a gap `code.changed` from it to the names whose word its text has. `basis` says `package server as of its last build`. If there is no such time, today's holes for broken code stay.

## 5. Three questions
**A. `mitos ask press --to mail.Send`** (a page in TypeScript, a server in Go). I ran it on `arch/shop3` today: `YES`, 7 steps, right, and no word on how sure [M].
```
yes, the code has this way. Its conditions are not checked
wrong: 2 of 7 steps only because a stored function fits (marked ~)
~ web/src/button.Button.onClick -> button.cancelButton.func1   web/src/button.ts:8   return { onClick: () => page.close("1") };
  ... page.OrderPage.close -> shop.orders.v1.Orders/Cancel     web/src/page.ts:13    const { cancel } = ordersClient(this.transport);
~ server/orders.Server.Notify -> server/mail.Send              server/main.go:20     ... Notify: mail.Send})
basis: TypeScript's types, which a cast can break; Go's type checker
```
Data: `sends` and `serves` meet at the operation as today. `onClick` and `Notify` are links by `ts.put` and `go.put`, so `fits`; the rest is `written`. The way comes from the walk over all links; the walk over `written` alone does not have the end. No `missing` line: a yes lacks nothing.

**B. "Can I delete `mail.Send`?" after `Notify: mail.Send` was removed and the import stays**, so `server` does not compile. Today [M]: `OPEN`, "a function that is kept somewhere can be missing", and the definition itself as text. All of it is needless. New:
```
server/mail.Send (server/mail/mail.go:4): nobody uses it, it can go
missing: none by the facts. server does not compile now ("mail" imported and not used), and each line with `Send` was still understood
tests: 0   text: 0
next: delete it, and the import at server/main.go:9
```
Each use of a plain function starts where its name is written. The word `Send` is in one line, its definition, and the checker explained all 213 word hits of this broken project [M]. So the state of `server` does not matter. For a method the answer adds each interface that needs it (`fits`), from the last links that compiled. A line `//go:linkname` is a mention too.

**C. "Who uses `target`?" where the only miss is an unknown form**: `function start(f: typeof target)`. Today: `COMPLETE`, "Nothing uses src/a.target directly", exit 0, and it is wrong [M]. New, with no rule for `typeof`:
```
src/a.target (src/a.ts:1): 1 use
  src/a.ts:2  start   export function start(f: typeof target) { return f; }     (named here, and no rule of Mitos knows this form)
missing: none by the facts
```
The checker gives each identifier here a symbol, also after `typeof` [M]. The mention has no link, so it is listed with that remark. If the form hides the name (`list[0]()`), the word is nowhere. Then the reader's `switch` over kinds of syntax meets it: a kind without a case makes a gap `ts.form` that opens, and a list has `ts.unnamed`. **A form that a rule wrongly calls "no code" stays silent.** On 135 random programs a second walk had 14 such misses of 42 [E silent-1], and this design has no better answer to those.

## 6. The issues
P = prevented by the shape. S = becomes a stated weakness. W = still wrong. N = not touched. By design and not by a run, except where [M] stands. The state is after all 8 steps.

| Issue | | Part, and what is left |
|---|---|---|
| 1938 fixed argument | S | a yes says that conditions are not checked |
| 1939 `fmt.Stringer` | S | grade `wide`, with the source and "one of 275 types" |
| 1941 not built | S | `file.unread` names the build command. The time of a build stays |
| 1942 callers mixed | S | grade `fits`, "a stored function fits". A narrower rule can come later, with `told_drop` |
| 1944 lists, set members, `any` | S | `ts.unnamed`, `ts.any`. W: no. 35, a function cast to a number |
| 1945 library or language calls | S | `ts.language`. W: 22, 27 and 32, as in `silent-1` |
| 1946 ways that cannot happen | S | `ts.fits-form` is `wide` |
| 1947 always OPEN | S | the 23 to 68 calls of unknown values are one `unless` line and open nothing |
| 1954 checks of CI | S | each command is a target or a gap `ci.unknown`. W: form 3, where a build stands in for a program that links |
| 1955 PASSED for bad files | N | the state of files during a run |
| 1956 no main branch | N | a fix in `defaultBase` (`Cli/Repo.lean`), of no concern to an answer |
| 1957 stale answers | P | the key has all that the reader asked the disk, with the answers |
| 1958 same signature | S | "has to change too" is a list of its own with its own `missing` line. A method that calls itself is a mention |
| 1959 library calls a method | S | `go.library` at the call that hands the value over. The first line says `unless` and not `NO` |
| 1960 interceptors | S | `grpc.around` at each operation |
| 1961 TypeScript | S | 1 to 3 `ts.unnamed`; 4 the `switch` refuses `??=` when it is built; 5 is P, a mention |
| 1962 users that are none | S | group `written` has only mentions, so all three kinds are in the lower groups |
| 1963 two programs | P | code of the asked program and code after an operation are two points, `skip` drops packages that are not imported [C, with a small ledger] |
| 1964 needless OPEN | P | each word is explained: a method of an interface, a comment. A `.json` is text. A test is a mention |
| 1965 CSLib error | N | a mistake in the reader for Lean |
| 1966 reading again | P | a key for each reader, then units. N: the memory of Node |
| 1805 Raft, queues | S | `go.data` where a value leaves. I did not show that the place on the way to Raft is the one that is named |
| 1814 tests, each line | P | mentions have tests and each line |
| 1831 Lean instance | S | `lean.no-trace` is a gap at the name, so each "no" that meets it cites it |
| 1862 `init` | S | `go.start` from each `main` |
| 1896 not UTF-8 | P | words are looked for in bytes, and a file without a part is `file.unread` |

**P 6, S 17, W 0 as a whole (5 parts of 3 issues), N 3.** Two thirds are "stated" and not repaired.

## 7. The order of work
Size is a guess, in changed lines. Each step merges alone.

| | Step | It deletes | It wins | How we know | Size |
|---|---|---|---|---|---|
| 1 | **Two head lines and groups**, from the facts of today: `can-be` is `fits`, more than 10 types or `apart` is `wide`. `Mitos/Missing.lean` with `only` | `Cli/Apart.lean` (53), exit code 3 for `ask` and `uses` | 58% of the names in 200 `--back` answers on Prometheus and 17% on etcd go to the `wide` group [M] | the 9 mock operations of `GetAppResourcesTree` in Argo CD are apart, the 21 right ones are not | 250 |
| 2 | **Mentions** in the readers for Go and Lean (`.ilean` has them), `Cli/Written.lean`, tests of Go for `uses` | `Wired.unread`, `unreadPart` (`Cli/Direct.lean:56`, `:98`) for read files, "nobody lists a second line" | 1814, 1896, 1964, the end of question B. etcd `server`: of 27,839 word hits 9 are in unread files and 299 are not explained, the eight that I looked at were all text [M] | 40 functions of etcd against `gopls references`, as in 1814: none missing | 500 |
| 3 | **A key for each reader** from what it asked | the `find` lines in `Cli/Reader.lean:113`, `:128`, the tree in the key | 1957. A README reads nothing, today 10 to 18 s [1966] | the table of `data-3`, section 6, as tests | 400 |
| 4 | **Rule book**, `by_` in links and gaps, `unless`, the rules of Go and gRPC | `why` as free text, `alike`, `notFollowed` (`Cli/Config.lean:66`), `note` | 1959, 1960, 1862, 1805, 1831 say what they rest on. No new open answer | the stored misses of `go/` are no plain `NO` any more. Count cited sentences on etcd | 700 |
| 5 | **Programs**: two points and `skip` | – | 1963. A `main` of etcd reaches 34% fewer names, of Argo CD 36% [E silent-2] | the example of 1963, and no lost step in Argo CD | 150 |
| 6 | **TypeScript**: `switch` with `never`, mentions, `ts.*` rules | the 23 to 68 holes to everything | 1961, 1944, 1945 stated, 1947. Mentions of Renovate: 11.9 s on top of 7.6 s for the program, today's reader needs 94 [M, without its packages] | 135 random programs with a new seed: how many of the wrong ones are a plain `no`? Today 42 | 900 |
| 7 | **The table** in place of JSON | `Cli/Found/Line.lean` (110), the JSON writers | 438 to 86 ms (Argo CD), 2,534 to 349 ms (Renovate) [E data-1] | same digest of the facts, a cut file is refused | 700 |
| 8 | **Go by unit**, a join, last links for changed declarations; `canBe` in Lean first | after a trial most of `broken*.go`, `lost.go`, `repair.go`, `overlay.go` (1,081) | after an edit 0.10 s (etcd server) and 1.04 s (Argo CD) in place of 1.8 and 7.9 [E data-1] | 0 lines missing and 0 extra on the last 100 commits, and also on commits that do not compile | 3,000 |

After step 1 comes a trial with agents, before anything else is built on the words: same questions, today's head against the new one, counted by wrong names in the final list and by searches after the answer. **If agents do no better, the head goes back and steps 2, 3, 5, 7 and 8 still stand.** The skill has to be offered in the project, or nobody asks at all [E agents-1].

## 8. What I rejected, and the case against this
- **A checker for the flow of functions** (`Flow.lean`) as a step of its own: 0 of 27 issues, and no answer has a word for it. It comes back when 1942 is made narrower.
- **The second walk with owed ways in the program**: as holes it opens 24 to 77 of 120 forward answers in Go [E silent-1]. It stays outside as a finder of missing rules, for which a new `unless` or a link is then written.
- **Raw text as the net, without a type checker.** I tried it: on Prometheus and etcd half of 300 names had a line that no fact explains, 81 and 25 lines at the 90th percentile [M]. With mentions it is about 1% of the hits, and those are text.
- **A number for "how sure"**, such as 0.8. Nobody can check it. **More than three grades**: the walk runs once for each. **A label for each language**: `basis` says it in words.
- **Mathlib or CSLib for the new theorems.** They need `least` (`Mitos/Sound.lean:101`) and nothing more. CSLib stays where it is, in `proofs/`.
- **SQLite, one shared table of strings, Lean's memory image**: [E data-1, data-3].

**The strongest argument against it.** `unless` turns a wrong promise into a true sentence that agents may not read. If each of the Go rules is on, 57 of 120 forward and 89 of 120 backward answers on etcd meet at least one gap [E silent-1; today 0]. So half of all answers for Go say "none, unless", often with the same two sentences. Agents did not act on `COMPLETE` or `OPEN`, and nothing shows that they act on this. Then 17 "stated" issues are 17 wrong answers with a note. A design that repairs 1959 and 1944 by better rules would help an agent that reads only the names.
My reply is weak: the sentence is short, it names a place, a repeated one is a sign to write the rule, and step 1 with its trial is cheap to undo.

Other weak points:
- The region of a gap can be wider than its sentence (section 3), and Lean does not see it.
- The bound of 10 types is a choice. It puts right names into `wide` too: they are listed later and not removed.
- "Each use of a plain function starts where its name is written" is itself an assumption. `x[name]` in TypeScript and `reflect` in Go need their gaps for it.
- Mentions were counted on two Go modules and in Renovate, where 62,651 of 501,576 words had no symbol, most likely since its packages are not installed there. Prometheus did not end within my 57 s. Not tried: Argo CD, a reader that writes them, the time for a whole question.
- Steps 4 and 6 need gaps that no reader prints today. That they come out as few lines is by the count of rules, not by a run.
