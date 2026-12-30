# Mitos redesign, final (2026-12-30)

Marks: [run] I ran it here. [session] measured in one of the seven research sessions. [compiled] Lean accepts it. [guess] a guess.
Base: design C, with parts of A and B, after a separate judge scored them 21, 20 and 18 of 30.

## 1. The decision
Mitos keeps its proved core and its readers. What changes is what an answer claims and where facts come from.

1. An answer says **which question** it answers: "what must I edit" or "what can run".
2. An answer has two lines about doubt: **what can be missing** and **what can be wrong**. COMPLETE and OPEN go.
3. Names stand in three groups: `written` (the code names it), `fits` (a type or a stored function fits), `wide` (one of more than 10 that fit, or only a name fits).
4. A reader takes a fact **from the compiler** where the compiler has it. Our own rules cover only the rest, and each rule has a sentence that an answer can cite.
5. A reader lists **what it asked the disk**. That list is the cache key and also the list of files that it read.
6. The compilers' own lists and outputs become **judges in our tests**.

## 2. What the source of the three languages changed
| Before we read the sources | After |
|---|---|
| Lean is the safest, since the kernel checked it | True for "what does this rest on". For "what runs" the compiled code is another graph. `extern`, `export` and `initialize` give a wrong NO [run] |
| TypeScript is slow, so build facts per file | Move the reader to TypeScript 7.1. The same questions took 9.2 s in place of 19.7 s on Renovate, and about 1 of 1,000 facts differs [session] |
| Go needs hand-written sentences about libraries | The library source can be read. The standard library asks for an interface at 362 places, and our list has 8 packages [session] |
| Wrong NO is the main problem | In small cases yes. In real code the lists are too long |

"Ask the compiler" is not a rule for everything:
- **Lean:** yes, as the union of kernel terms and compiled code. Compiled code alone loses functions that were inlined.
- **TypeScript:** partly. The checker knows names, callees and what fits. It does not know what runs.
- **Go:** in tests first. The object files know which types become interfaces, but a package that does not compile has none, and that is the normal state in the middle of an edit [run by the judge].

## 3. One list answers two questions today, and no design saw it
`mitos uses X` answers "what must I edit if the signature of X changes". `cli/README.md:86` says so, and a test in `CliTest/Suite/Direct.lean` pins it. Agents mostly asked "who uses X". For that question, users of *other* functions with the same signature are wrong names.
`uses noop` lists `z`, and `ask z --to noop` says NO [run].

- 15,161 of 16,291 such names in 29 questions about the TypeScript compiler, 93% [session].
- Mean users listed, today and without them, up to 1,500 functions each [run, `sib2.py`, with the rule of the prototype, from stored facts]: raft 5 and 3, etcd 4 and 4, Prometheus 25 and 18, Renovate 31 and 9. Lists over 100 names: Prometheus 63 and 20, Renovate 108 and 1.
- Which used ends count for "who uses X" [session, 190 true users]:

| Rule | Wrong left | True users moved out |
|---|---|---|
| X, and what can be X | 1,130 | 17 |
| **also what shares an implementation with X** | 1,202 | 3 |

The prototype uses the second rule: `up*(down*(X))` over `can-be`. It adds 25 lines and removes 5 in two files (`final/step1.patch`), without a change to a reader or a theorem. What it moves out stays as a count and in `--all`. Only 5 of the 29 questions are about interface members, and all the loss is there, so more of them are needed first.
Tests: all 38 suites, 6,052 of 6,055 checks pass. The 3 that fail are in two cases that pin the list of today (Direct, TypeScript).
Next cause after it: 806 names come from a predicate that goes into the parameter of `Debug.assert`.
A question about a large group is slow too: over 50 s on Renovate with stored facts, 8 to 11 s in one folder. The likely cause is `unreadPart`, which looks for each word of the group in each unread file (inferred).

## 4. Data
```lean
inductive Grade  | written | fits | wide
inductive Effect | finds (g : Grade) | unless | opens
structure Rule where id : String; says : String; effect : Effect; next : String := ""; broke : List String := []

inductive Asked
  | file (path : String) (hash : UInt64) | absent (path : String)
  | folder (path : String) (hash : UInt64) | command (run : List String) (dir : String) (hash : UInt64)

structure More where                                   -- beside the core, not in it
  rules : HashMap String Rule
  weak  : HashMap (String × Name × Name) String        -- the rule id of each link that is not `written`
  gaps  : List (Hole × String)                        -- the rule id of each hole
  asked : List Asked

inductive Missing | none | unless (gs : List Hole) | canBe (opens rest : List Hole)
structure Reply where question : String; missing : Missing; groups : List Group; siblings : Count; basis : List String; next : List String
```
- `Mitos.Link`, `Hole`, `Part`, `Query` and `Answer` keep their fields. One graph is enough: the kind of a link is `rel`, as today [run by the judge, one ledger with `uses` and `runs`].
- `opens`: this one place is unknown, go and look. `unless`: a written sentence about a library or the language that a person checks once.
- A part counts as "read" only if it asked for at least one file. Today both readers print `read: true` as a constant.
- If two incomplete sources cover one relation, the reader joins them and promises once. The core would believe each of them.

## 5. Owners and boundaries
| Module | It alone owns | It must not know |
|---|---|---|
| Reader, one for each language | its language, and what it asked the disk | the question |
| `Cli/RuleBook.lean`, new | every sentence that an answer can print | a language's syntax |
| `Cli/Store.lean`, new | keys and files | what a link means |
| `Mitos/`, as today | the walk and its check | languages, files, sentences |
| `Mitos/Missing.lean`, new | the theorems for the two doubt lines | wording |
| `Cli/Reply.lean`, new content | the whole answer as text and JSON, for `uses`, `ask` and `ask --to` | the graph |

## 6. What is proved
| Theorem | In words | State |
|---|---|---|
| `behind` | What an answer lacks lies behind a hole that it names | compiled (A) |
| `missing_none` | With "none", nothing is missing from the facts that the readers gave | compiled (C) |
| `missing_unless` | With "none, unless S", nothing is missing if the printed sentences hold | compiled (C) |
| `strong_iff` | A name is in the group `written` exactly if a way of written links leads there | compiled (A) |
| `told_drop` | A link may go only if a named gap takes its place | compiled (C) |
| `in_program`, `back_skip` | A walk that stays in one program loses nothing of that program | compiled (A) |

The types of section 4 compile too, with a small `missing_none` (`final/Types.lean`). All were compiled against today's core without `sorry`. They speak about the facts that the readers gave. **That a reader tells the truth is tested and not proved**, so no answer prints "proved" for a whole result.

## 7. The answer
```
server/mail.Send (server/mail/mail.go:4), what must I edit: 3 uses
missing: none, unless a library keeps it and calls it later (a.go:12)
wrong: 1 of 3 only because a stored function fits
  written
    server/main.go:20        main            Notify: mail.Send
    server/admin.go:8        Admin.Resend    mail.Send(id)
  fits
    server/orders.go:23      Server.Cancel   s.Notify(r.Id)
14 more use something with the same signature. They matter only if you change the signature (--signature)
basis: Go's type checker, without tests. Walk proved, reader tested
```
This is a drawing of the form, not output. Exit code 0 for every answer and 1 for an error.

## 8. The issues, after all steps
| Result | Issues | Count |
|---|---|---|
| Cannot come back in this form | 1957 stale answers, 1966 reading all again, 1896 unread file | 3 |
| Repaired by a planned step | 1814 tests and each line, 1862 `init`, 1963 two programs, 1964 needless OPEN | 4 |
| Still incomplete or too wide, but the answer names the doubt | 1805, 1831, 1938, 1939, 1941, 1942, 1944, 1945, 1946, 1947, 1958, 1959, 1960, 1961, 1962 | 15 |
| Not touched, each needs its own repair | 1954, 1955, 1956 about `checks` and `run`, 1965 CSLib error | 4 |

So a shape alone prevents few of them. Most are missing rules, and the shape makes them visible. A form that nobody listed and that a reader wrongly takes for "no code" stays silent: 14 of 42 wrong answers on random TypeScript programs [session].

## 9. Order of work
Each step is one or a few pull requests and helps alone.

| # | Step | How we know that it worked |
|---|---|---|
| 1 | `uses`: users of siblings apart | `noop` example, tests of the CLI, Renovate numbers |
| 2 | Small wrong answers, one PR each. Go: the hang on an import that starts with "/", bodies lost if GOROOT is the project, `init`. Lean: `extern` with `export`, `initialize`. TypeScript: a module given to an `any` | the new coverage cases turn green |
| 3 | `Asked` as the key, one for each reader | the three stale cases of 1957. An edit of a README reads nothing |
| 4 | The new reply, then a blind trial, old answer against new | agents act on the lines. If not, the words go back and the groups stay |
| 5 | TypeScript reader on 7.1 | every printed line equal on Hono and Renovate, apart from the known groups |
| 6 | One program for each question | the example of 1963 answers NO |
| 7 | Compilers as judges in tests, tests of Go, each line of a use | put back a repaired bug, and the judge finds it |
| 8 | Measure speed again. Then the binary table, then Go by package | only what is still slow |

Steps 2 and 3 need no new design decision. Step 1 changes what `uses` means by default. Step 4 is the only one that can fail as an idea.

**TypeScript 7.1, known traps** [session]: a member that only an index signature allows now has a declaration, so a hole would turn into a wrong NO. After an update the API can still show the old text without an error, so compare the text with the disk. Six old JavaScript forms lose their callee, so keep 6.0.3 or a hole for such files.

## 10. The owner's five ideas
| Idea | Verdict |
|---|---|
| Two groups, proved and possibly wrong | Yes in spirit, as two lines. "Missing" and "wrong" are separate doubts, and one label hides one of them |
| Proofs on CSLib and Mathlib | Not now. No theorem here needs them, and a proved checker behind the solver prevents 0 of 27 issues |
| Interface from what agents needed | Yes. It gave the two lines, the groups and the next command. Nobody has shown yet that agents then answer better, so step 4 has a trial |
| Binary data | Yes, but late. The table is 5.5 times smaller and loads 9 times faster, which saves about 0.35 s in Argo CD. Most of the wait after an edit is reading code |
| Compiler proof methods | One pattern, "a small proved check accepts an unproved result", is in Mitos already. The compilers' lists and outputs helped more than their proofs |

## 11. Left out
- Facts from before an edit as the normal answer (A): no evidence for TypeScript, and commits are not edits.
- A proved join of raw Go facts (B): its own count says it prevents no issue.
- Rules and grades as fields of core types (C): tables beside the core do the same and change no proof.
- A second walk that opens every unknown place: it would open 20 to 33% of forward answers in Go, nearly all without need.

## 12. Open for the owner
1. The words of the two lines.
2. Step 4 comes before or after TypeScript 7.1.
3. Whether the new coverage cases and three projects go into a pull request.
