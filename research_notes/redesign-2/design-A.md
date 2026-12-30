# Design A: the smallest change

Marks: [M] measured by me today, [E: file] number from the evidence, [C] compiled in Lean by me, [I] inferred, [G] guess. "Evidence" is `in/`.

## 1. The shape
1. Readers, core and walk stay. No line of today's core (`cli/Mitos/`) changes. The new theorems stand in new files.
2. The verdict words go. An answer names its **reasons**: where names can be missing, and which names can be wrong.
3. This rests on one new theorem, `behind`: *what an answer lacks lies behind a hole that it names*. It holds for each answer, not only for a complete one.
4. A reader says three more things: the **rule** of a link that is not plainly written, the **programs**, and what it **asked** of the disk.
5. What a reader asked is the cache key, and also the list of files that it read. Two guesses of today go away.
6. After an edit the answer comes **at once from the last facts**, and it says so. The reader runs behind it. This works for all three languages, for broken code, and before the first build.
7. State: each **reader** owns its rules and what it asked. The **store** (in the common Git folder) owns snapshots: one table for each reader and key. The **CLI** owns "which snapshot, which files were edited since". The **core** owns nothing.
8. Proved: the walk, the reasons, the groups, the step to old facts, the table on disk. Tested: readers. Assumed: Go's and TypeScript's checkers. For Lean the facts come from the kernel. Each answer says which.
9. JSON between reader and `mitos` is replaced by one table with a check sum.
10. Where small is not enough: fresh facts of a large project still take seconds (step 8), and TypeScript has no design for parts. Line 6 makes both bearable; it does not solve them.

## 2. The data

### In Lean: the core stays, five small types come [C, `lean/Types.lean`]
`Link`, `Hole`, `Part`, `Ledger`, `Query` and `Answer` stay as they are (`cli/Mitos/Ledger.lean:29,61,76,86`, `Walk.lean:30`, `Answer.lean:37`). `Ledger.inGroup` is already a table beside the links. The new knowledge is kept in the same way, in `Found` (`cli/Cli/Found/Basic.lean:66`).

```lean
inductive Basis | written | fits | guess          -- the source names it / its type fits / something general, or a name alone
structure Rule where (id : String) (basis : Basis) (says : String)   -- `says` is what an agent reads
inductive Asked
  | file (path : String) (hash : UInt64)   | absent (path : String)
  | folder (path : String) (hash : UInt64) | command (run : List String) (dir : String) (hash : UInt64)
structure More where                              -- new in Found
  rules    : HashMap String Rule
  weak     : HashMap (String × Name × Name) String   -- the rule of each link that is not `written`
  assumed  : HashMap String String                   -- by `why`: the rule that a hole stands for
  place    : HashMap String String                   -- by `why`: the place to read
  programs : List (Name × String)                    -- a main, and the group of what it imports
  asked    : List Asked
inductive Missing | none | noneIf (assumed : List Hole) | canBe (gaps assumed : List Hole)
```

| Thing | How it is represented |
|---|---|
| Fact | a row of a reader, as today (`Fact`, `Found/Line.lean:22`) |
| Link | as today. Without a rule it is `written`: the source names it at `at_`. A rule that nobody described counts as `guess` |
| Who found it | the reader by the unit (`Part.who`), the rule by `weak` |
| Hole | as today: "nobody could follow this place" |
| Assumption | **a hole with a rule**: "I followed a written rule here, and it can be wrong", such as "sort calls only Len, Less and Swap". It never counts as "can be missing", and it is always shown |

I first put `kind` and `at_` into `Hole` itself and built a copy of the CLI: the core needed one repair, but the constructor in `Line.lean:102` and the round trip `ofJson_hole` broke. Tables beside it cost nothing, so I took these.

**Goes away:** the words `COMPLETE` and `OPEN` of `ask` and `uses` and exit code 3 (nobody used it [E: agents-1, 4.5]); the line `apart` and `Cli/Apart.lean` (53 lines); the free text `note`, which becomes a hole with a rule; `Reader.env`, `Besides`, `foldersIn`, `outside`, `hashes` (`Cli/Reader.lean:21-226`, about 80 lines); the guess `Wired.unread` (`Direct.lean:56`); the constant `read: true` (`readers/go/main.go`); JSON as the format of the store.

### What a reader writes: one table
From the measured one [E: data-1]: 12 bytes (version, length, check sum), then the strings, each once, then rows. A row is a tag of one byte and numbers of strings.

| Tag | Row |
|---|---|
| 1 link | rel, from, to, path, line, rule (0: `written`) |
| 2 hole | rel, end, end, why, path, line, rule (0: a gap) |
| 3 name | rel, name, file, registered, first and last line, hash of the text |
| 4 group, 5 call, 6 lost call | the fields of today |
| 7 rule | id, basis, says |
| 8 program | name of the main, group |
| 9 asked | kind, path or command, hash |
| 10 unit | unit, rel, who: "I can report this relation here" |

A tag that is not known, a wrong length or a wrong sum is refused, and the reader runs again. Row 10 is not enough for `read`: `mitos` counts a relation as read only if the unit has at least one file in `asked`. Today a reader that reads nothing says `read: true` for all five relations [M: Go reader with the root `.`; also E: proofs-1].

### After an edit
A snapshot is `(reader, asked, table)`. `mitos` asks all of `asked` again (30 to 160 ms [E: data-3]):
- **Nothing differs:** the facts are fresh.
- **Something differs:** the snapshot stays, and each edited file `f` gives: the rule `before-edit` (guess) on links at `f`; for each relation a gap from the names of `f` to the words in its text now, and one from everywhere to the names of `f`; and one assumption for the rest: "no other file changed its meaning". The reader starts in the background.
- **A `go.mod`, the output of a command, or more than 20 files [G]:** only the assumption, with that name. Above 20 `mitos` waits for the reader.
- **The new read has code that does not compile:** the last snapshot of that reader that did compile stays in use, with the edits since then.
- **No snapshot at all:** the same path with no old facts. The answer is text, marked so, with the seconds or minutes that the reader or the build needs.

**Is the assumption good?** I replayed commits with today's Go reader and compared all links before and after [M, `replay-*.txt`]:

| Project | commits | links that came | links that went | of these not at an edited file and not to or from a name in one |
|---|---|---|---|---|
| raft | 42 | 492 | 304 | **0** |
| Prometheus | 20 | 110 | 61 | **0** |

One more raft commit is left out: its parent does not compile, and there 821 links elsewhere go. This is why only a snapshot that compiled is kept. The assumption is not a law: with `func mk() A` changed to `B` in `a.go`, `mk().F()` in the unedited `b.go` leads to a method in the unedited `c.go` [M]. So it is said in the answer. Not measured: TypeScript (types flow further there), single edits instead of commits.

## 3. The boundaries

| Module | Signature | May know | State |
|---|---|---|---|
| Reader | `root, calls → table` | its language, the disk | tested by programs that are run |
| `Store` | `last : Reader → IO (Option Snapshot)`, `put` | bytes and hashes, no language | table proved; that Go and TypeScript write what Lean's `encode` writes is tested |
| `Now` (new, replaces the key in `Reader.read`) | `again : List Asked → IO (List Asked)`; `edited : Found → List (String × String) → Found` | files and texts | `edited` proved, `again` tested |
| `Assemble` | `Gathered → Wired`, as today | wires, no language | proved, as today |
| Core | `ask : Graph → Query → List State → Option (Answer ..)`, as today (`Find.lean:37`) | links and holes | proved |
| `Head` (new) | `missingOf : More → List Hole → Missing`; `groups : Answer .. → More → List (Basis × List State)` | rules | proved |
| Text and JSON | `Head → Code → String` | words | tested |

**Theorems** [C, all in `lean/Design.lean` and `lean/Types.lean`, no `sorry`, only `propext`, `Classical.choice`, `Quot.sound`; checked against today's core]:

```lean
-- Missing: what an answer lacks lies behind a hole that it names. Today's `not_reached` is the case without holes.
theorem behind (ha : Accounted G.ledger a.rels W) {t : State} (r : Reach q W starts t) (h : t ∉ a.states) :
    ∃ s ∈ a.states, ∃ l u, W l ∧ Takes q s u l ∧ ∃ o ∈ a.holes, o.covers G.ledger.inGroup l = true
-- "none missing, if …": with only assumptions, and none of them hiding a link, nothing is missing.
theorem none_missing_if (ha : Accounted G.ledger a.rels W) (assumed : Hole → Bool) (hc : missing a assumed = [])
    (hold : ∀ o ∈ a.holes, assumed o = true → ∀ l, W l → l ∉ G.ledger.links → o.covers G.ledger.inGroup l = false)
    {t : State} (h : t ∉ a.states) : ¬ Reach q W starts t
theorem missing_none : missingOf m hs = .none ↔ hs = []
-- Wrong: a name is in the sure group exactly if some way of only strong links leads there. `strong a ok` is a ledger of the hops of `a`.
theorem strong_iff (b : Answer (strong a ok) q starts) {t : State} :
    t ∈ b.states ↔ Reach q (fun l => l ∈ G.ledger.links ∧ ok l = true) starts t
-- One program: a walk that enters only what the program has loses nothing of it. `skip` is there today.
theorem in_program (hP : ∀ l, P l → W l) (hi : ∀ s t l, P l → Takes q s t l → inside t = true) (r : Reach q P starts t) :
    Reach { q with skip := fun s => !inside s } W starts t
-- Old facts: true whatever the edit was, and what exactly the assumption is.
theorem edited_true : (edited now rest p).True g New
theorem edited_if (h : p.True g Old) (near : ∀ l, New l → l.rel ∈ p.read → Old l ∨ ∃ o ∈ now, o.covers g l = true) :
    ({ p with holes := p.holes ++ now } : Part).True g New
-- No file is passed over in silence. (Its form for files, `left` gives the reason why a file does not matter.)
theorem no_silent_file (hf : f ∈ fs) (hr : r ∈ rels) :
    f ∈ asked ∨ (left f).isSome ∨ ∃ h ∈ fileHoles asked left rels fs, h.rel = r ∧ h.src = .name f
```
Also compiled: `missing_noneIf`, and `back_skip`, so that the far end can still give a "no" when a walk stays in one program. **Not compiled:** `leads_no` (`Leads.lean:43`) with that `skip`, which today asks for a question that skips nothing; the table with the rows 7 to 10; how `edited` makes its holes from text; the text of answers. The round trip in data-1 is the evidence's proof, not mine.

`strong_iff` replaces `without` in `Apart.lean`, which has no proof. The second walk goes only over the hops of the first, so it is short [I].

**Not claimed:** that a reader's facts are right. **From the proved compilers** I take one pattern: an unproved part gives a result, and a small proved check accepts it. `Answer` is that already; the table and `asked` get the same form. **CSLib and Mathlib:** nothing for the core. The evidence looked, and only CSLib's simulation would help, for a step (source to facts) that this design does not take.

## 4. The answer
Two lines and a source line, then the names. The rule that picks the words is `missingOf`, and for names the weakest link on their best way.

| Case | Line |
|---|---|
| no hole | `missing: none found by the rules of the Go reader` |
| only assumptions | `missing: none, if <says> (<place>)` and `, and 3 more like it` |
| a gap | `can be missing: <why> (<place>)`, then `next:` with one command or `read <place>` |
| all names `written` | `wrong: none. Each step is written in the code; conditions are not read` |
| some `fits` | `12 directly, 30 through an interface or a stored function that fits` |
| some `guess` | `can be wrong: 9 of 30 only through <says>`, and these 9 names stand apart |
| `--to`, no way, no gap | `NOT BY CALLS`, and what is not followed (`Config.notFollowed` today); never `NO` |
| old facts | `before your edit of a.go, b.go. Fresh in about 12 s: ask again, or --wait` |
| source line | Lean: `facts: Lean's kernel`; Go: `facts: Go's type checker`; TypeScript: `facts: TypeScript's checker, whose types can be wrong by design`; each with `read by a tested reader, walk proved` |

- **Which reason first?** For `--to B`: holes that both the walk from A and the walk back from B name, since one missed link there closes the way. Then those whose far end is a name, then a group, then "anything". At most 3, and the count of the rest.
- **The word "proved"** stands only next to "walk". The owner's two groups are `written` and `fits` without a gap, and all else. I would not call the first one "proved": the links under it are only tested.
- **Broken code:** no special words. It is an old snapshot, or, if there is none that compiled, the holes that the readers make today (`readers/go/broken.go`).
- **A name that is not found:** the three nearest names, and "Go is here, and mitos.toml does not follow it" if so.
- **JSON:** the same, with nothing that the text lacks:
```json
{"question":"uses","of":"server/mail.Send",
 "missing":{"possible":true,"gaps":[{"why":"…","at":"a.go:3"}],"assumed":[{"rule":"go.edit-elsewhere","says":"…","at":""}]},
 "wrong":{"possible":true,"by_rule":[{"rule":"before-edit","count":1}]},
 "facts":{"go":{"from":"type checker","fresh":false,"edited":["server/orders/orders.go"],"ready_in_s":2}},
 "names":[{"name":"server.main","at":"server/main.go:20","basis":"written"}],"next":["read server/orders/orders.go:23"]}
```
Exit code 0 if there is an answer, 1 if not. `mitos rules` and `mitos checks` keep their words for now.

## 5. Three questions
Links and places are from real runs of today's `mitos` on `arch/shop` [M]; the form is new and not built.

**`ask press --to mail.Send`.** The TypeScript reader gives `press → Button.onClick` (written), `onClick → cancelButton.func1` (rule `ts.put-there`, fits), then `close`, and `sends Orders/Cancel`. The Go reader gives `serves` from `Server.Cancel`, `Server.Notify` (written) and `Notify → mail.Send` (`go.put-there`, fits). The ends meet at the name of the operation, as today.
```
web/src/button.press → server/mail.Send: YES, 7 steps
wrong: not sure at 2 of 7: this function was put into Button.onClick (button.ts:8) and into Server.Notify (main.go:20); others can be there too
  … the 7 steps with their lines, as today …
facts: TypeScript's checker, whose types can be wrong by design; Go's type checker. Tested readers, walk proved
```
A YES has no line "missing", since it lacks nothing that matters.

**"Can I delete `mail.Send`", while `orders.go` does not compile.** Today `uses` says OPEN with three reasons [M]. One, "mail.go has the word Send, and no reader says anything of it", is needless: the reader did read that file. With this design the snapshot from before the edit answers:
```
server/mail.Send (server/mail/mail.go:4): 2 uses, not free to go
can be missing: only in your edited file server/orders/orders.go; its text has Notify, which counts as one with Send, at line 23
if: your edit changed no type that other files use
  server/main.go:20             main           Notify: mail.Send
  server/orders/orders.go:23    Server.Cancel  s.Notify(r.Id)      before your edit, the line is still there
next: change these 2 lines, then ask again. Fresh facts after that: about 2 s, and they need code that compiles
```
The agent knows its own edited file. What it cannot know is the rest, and that part is from code that compiled.

**"Who uses `lib/modules/manager/api`" in Renovate,** where the only miss is `await import('../../lib/modules/manager/api.ts')` at `tools/utils/modules-data.ts:21`. Today the answer lacks it and is COMPLETE [E: silent-1]. Two cases, and the second is the honest limit:
- *The walk of the reader sees the place* (step 7): it is a gap with exact ends, so `can be missing: tools/utils/modules-data.getModulesData, an import() that no rule follows (tools/utils/modules-data.ts:21)`, `next: read that line`. The missed name itself is in the answer.
- *The walk does not see it either:* `missing: none found by the rules of the TypeScript reader`, and this is wrong. For random programs that was 14 of 42 misses [E: silent-1]. The words claim no more than the rules, but an agent can still be misled.

## 6. The issues

| Issue | Prevented | Weakness is said, with a place | Said only in general | Still wrong | Not touched | By which part |
|---|---|---|---|---|---|---|
| 1938 fixed argument | | | x | | | "conditions are not read" |
| 1939 Stringer, Context | | x | | | | rule: interface from outside is `guess` |
| 1941 not used here, missing build | | x | | | | answer without facts, with the wait; files of no target are left out with a reason |
| 1942 second helper, iterator | | x | | | | rule where the reader prints `uses` in place of `takes`: "callers are not kept apart" |
| 1944 TS lists, any | | x | | | | step 7; 17 of 17 stored TypeScript misses seen, but not each form |
| 1945 TS, language calls | | x | | | | step 7; numbers 22, 27 and 32 stay silent |
| 1946 TS ways that cannot happen | | x | | | | rule: fits by its form only |
| 1947 TS always OPEN | | x | | | | reasons in order, one line. The 30 to 70 wide holes stay until somebody narrows them |
| 1954 checks of CI | | | | | x | |
| 1955 PASSED for bad files | | | | | x | |
| 1956 no main branch | | | | | x | |
| 1957 stale answers | x | | | | | `asked`; all three cases noticed in the trial [E: data-3] |
| 1958 same signature | | | | x | | a missing rule of the Go reader. No shape makes it |
| 1959 library calls a method | | x | | | | step 7, assumption at the call; all three forms seen |
| 1960 gRPC interceptors | | x | | | | step 7; 3 of 3 seen |
| 1961 TS types without a name | | x | | | | step 7; all five seen |
| 1962 users that are none | | x | | | | rules: fits by its name alone; a library may call it |
| 1963 two programs | x | | | | | `programs` and `skip` |
| 1964 needless OPEN | x | | | | | `asked` for 1 and 2, a fixed list of endings for 3; 4 says "only a test has it" |
| 1965 Lean, described twice | | | | | x | |
| 1966 reading again | x | | | | | a key for each reader, old facts; its part 3 (memory) is not touched |
| 1805 Raft, queues | | | x | | | `NOT BY CALLS` and what is not followed |
| 1814 tests of Go | | x | | | | "tests are not read: 3 lines have the name" |
| 1831 note at a `NO` | x | | | | | the note is a hole with a rule, so it opens both directions |
| 1862 `init` | | x | | | | assumption "each `init` of its packages runs first" |
| 1896 not UTF-8 | x | | | | | `asked` and `no_silent_file` |
| **26** | **6** | **13** | **2** | **1** | **4** | |

Six of the 13 (1944, 1945, 1959, 1960, 1961, 1862) need step 7. Before it they stay wrong.

## 7. The order of work
Effort is a guess for an agent with review.

| # | Step | Deletes | Wins | How I know | Effort |
|---|---|---|---|---|---|
| 1 | **The head.** `behind`, `missingOf`, the two lines, `NOT BY CALLS`, near names, "not followed", a file that cannot be read is a gap. No reader changes; today's `apart` gives the first "can be wrong" | `COMPLETE`, `OPEN`, `NO`, exit 3 in `ask` and `uses` | 1896, 1831, half of 1805. "9 of 30 only through a mock" is said, where agents had 9 to 31 wrong names under COMPLETE | `eval/coverage` with the new words; one blind trial, old head against new | 1 to 2 days |
| 2 | **`asked`**, one key for each reader, keep 3 snapshots [G] | `env`, `Besides`, `outside`, `hashes`, `Wired.unread`, `read: true` | 1957, 1964. README edit: 10 to 18 s to nothing; Go edit without TypeScript: 40 to 50% of the wait. Branch and back: 18 s to nothing | the cases in the table of data-3, with `.git/info/exclude` | 3 days |
| 3 | **Old facts at once** | the wait before each answer after an edit | After an edit 1.6 (raft), 13 (etcd), 25 (Argo CD), 94 s (Renovate) become about the time of the same question again: 0.1, 0.5, 1.8, 1.1 s [E: 1966; that they carry over is I] | replay 100 commits of four projects, also TypeScript: each name that differs from the fresh answer must stand under a reason | 3 to 4 days |
| 4 | **Rules on links** | `apart`, `Cli/Apart.lean` | 1939, 1942, 1946, 1962 are said. In Prometheus 396 of 410 wrong lines come from five names, all of 1962 no. 1 | count of `guess` names in the lists of #1684: the wrong ones must be there, the right ones not | 2 to 3 days |
| 5 | **Programs** | nothing | 1963; a `main` reaches 34% (etcd) and 36% (Argo CD) fewer names | those counts, and the example of 1963 | 2 days |
| 6 | **The table** | JSON lines and their round trip proof | 0.35 s a question on Argo CD, 2.2 s on Renovate; 5.5 times smaller; damage is refused | same facts by digest; Lean's `encode` against both writers | 3 days |
| 7 | **Assumptions from a walk in the reader**: first `init`, no body, gRPC; then TypeScript; then "library asks" of Go | the limits in `readers/README.md` that nobody sees in an answer | six issues; 28 of 42 unknown misses said | random programs with a new seed each time; Argo CD must not get slower than twice (the trial took 151 s against 21) | 1 to 2 weeks |
| 8 | **Go: libraries from stored export data, all of the project read again** (option E of data-3) | the type check of libraries | fresh facts of Argo CD's root module in about 3.9 s, not 7.9 (one run) | the 105 random edits of the prototype | 1 week |

After step 3 look at one number: how often a fresh answer differs from the old one. If it is small, reading Go in two steps is not worth 2,900 lines.

## 8. Rejected, and against this design
- **Go in two steps with a join** (0.1 to 1 s fresh). The best numbers of the evidence, but about 2,900 lines, Go only, broken code refused, up to 130 MB of export data. Step 3 gives an answer sooner and for each language. If step 8 is too slow for real use, this comes back, and the join then belongs into Lean.
- **The proved checker of flow behind the reader.** It prevents 0 of 27. It is right as soon as somebody makes answers narrower for 1942. Not before.
- **Owed ways as holes that all count.** 20 to 33% of forward answers in Go open, nearly all without need. As assumptions they cost one line.
- **`by` inside of `Link`.** Two rules for one link would be two links, and each theorem would see it.
- **Parts for each folder, one store for all worktrees, SQLite, Lean's memory image.** No measured need after step 3.
- **All interface calls as "can be wrong".** Then most of Go is in that group, and the group says nothing.

**The strongest argument against it.** Its most visible win, a fast answer after an edit, comes from facts that are old. The proof about them (`edited_true`) is true for a cheap reason: a hole over everything. So all rests on one sentence in the answer, and the evidence says that agents hardly act on such sentences: they did not act on OPEN. If an agent changes a type and asks who is affected, that is just the question where the old facts are weakest, and it is a common question. My 62 commits show no such case, but commits are finished work and Go only; TypeScript's inferred types go further (`up(f)` for `f()` in the evidence). A design with parts and a join gives the right answer there and needs no such sentence.

**Second:** most of the table is "said" and not "prevented". 13 issues become a line that somebody has to read. The rules that would make the answers right (1958, 1959, 1961) are ordinary work in the readers, and this design does none of it.

**Third:** `Basis` is given by the reader and checked by nobody. A link marked `written` that is a guess makes the line "wrong: none" false. Only the lists of #1684 and random programs can find that.
