# Judgement of designs A, B, C (2026-12-30)
Marks: [run] I ran it today (projects in `J/`), [src] I read it in the source, [E: file] number from a report that I did not repeat, [I] my inference, [G] guess.

**In short.** Base: **C**, because it alone answers "what must I edit" from the written words and not from the graph. Take from A the unchanged core, from B the "1 of 14 fits" line.
"Ask the compiler, not the text" holds for Lean, half for Go and hardly for TypeScript. Keep it as two named questions and as a check in tests, not as the new architecture.
The best first step is in none of the designs: `uses` lists users of *other* functions as direct users, under COMPLETE.

## 1. Scores (0 to 5)
| Point | A | B | C |
|---|---|---|---|
| 1 Gaps | **3** 6 prevented, 13 said (§6). Six of the 13 wait for step 7 | **3** 6 / 13, but two "prevented" are thin: 1965 never run, 1958 makes a list longer that is already too long | **4** 6 / 17. Mentions (§2) prevent 1814, 1896, 1964 by the shape. 17 are only said |
| 2 Honest label | **3** two lines, "proved" only beside "walk" (§4). But `facts: Lean's kernel` stands beside a "no" about running, and that "no" is wrong (check 3) | **4** `proved from the facts`, one text for each language, the widest step named (§4) | **4** never prints "proved", and `missing_unless` says just what is printed. Same Lean mistake in `basis` |
| 3 Useful | **3** after each edit `edited` puts a gap from everywhere to the edited names (§2), so the usual question is weak again | **3** says itself that only 12 to 16% of forward names have a written way | **3** "unless" on 57 of 120 Go answers (§8). Mentions remove needless OPEN |
| 4 Speed, storage | **3** quick because old. Fresh facts come last. TypeScript not measured | **3** real numbers, but late (step 7) and Go only | **3** the same, step 8, 3,000 lines |
| 5 Simple | **4** core untouched, about 80 lines of keys go. Minus: tables keyed by the display text `why` | **2** a join in Lean (steps 5, 6) that its own §8 says prevents 0 issues | **3** one rule book, one `Reply`. Minus: new fields in the core's `Link` and `Hole`, which A tried and dropped |
| 6 Path | **4** each step helps alone. Step 1 needs no reader change | **3** steps 1 to 4 good, 5 and 6 for a need nobody showed | **4** step 1 is small, has a trial and a way back |
| **Sum** | **20** | **18** | **21** |

A and C are close. What decides is `Mention` (C §2) against old facts (A §2): the new evidence supports the first and says nothing for the second.

## 2. What the new evidence breaks and confirms
**All three**
- Broken: "for Lean the facts are the kernel's, so they are the best". The term does not say what runs. An `extern`/`export` pair and an `initialize` give a wrong NO [run].
- Broken: "TypeScript is slow, so it needs parts or old facts". 7.1.2 is out and its checker can be asked [run]. About 10 s for names, calls and 20,000 comparisons of Renovate [E: ts-1]. No reader exists on it yet.
- Broken: hand-written sentences as the main answer for Go's libraries. 362 places in std ask for an interface, and our list has 8 packages [E: go-1; list: src]. Read the library instead.
- Confirmed: say "can be missing" and "can be wrong" apart. Confirmed: a question is about one program.
- Not seen by any: a bug can beat a design. The Go hang and "all bodies dropped" [E: go-1] are worth more than any new form.

| | Breaks | Confirms |
|---|---|---|
| **A** | `written` is not sure: `(m as any).K` gives a plain `uses` link to each export of `m` [run], so "wrong: none" would be false. Old facts were replayed for Go commits only | Core unchanged is enough. `programs` with `skip` |
| **B** | "Lean: nothing to join" (§1): `extern`/`export` is a join by C name. `together_iff` follows the same signature further, while that group is already 4,005 functions in the compiler. "The checker is the cost" is a fact about version 6 | Raw facts for each package and a join are how Go's compiler and linker work. No raw join for TypeScript: ts-2 says the same |
| **C** | "Each use of a plain function starts where its name is written" fails for `any`, `linkname`, C. The `switch` with `never` finds forms, but most TypeScript misses are values behind types. `go.library` as a sentence should be read from the library | Mentions: a use in a closed branch or in a generic that nobody uses is in no object file [branch: run], so edits need the source. The bound of 10 types hits real hubs: `error.Error`, `Stringer.String`. A rule book for what no compiler knows |

## 3. The base and what to graft
Base **C**: §1 lines 1, 3, 6; `Mention`, `Rule`, `Grade`, `Effect` (§2); `missing_none`, `missing_unless`, `sure` (§3); the reply of §4; the trial after step 1 (§7).

| Take from | Part | Why |
|---|---|---|
| A §2 | tables beside the core (`More.weak`), but keyed by rule id and never by the text `why` | `Mitos.Link` and `Hole` keep their fields |
| A §2 | `Asked`, and `read` only if at least one file was asked for | the key and the list of files are one thing. Today `Read: true` is a constant (`main.go:101`) |
| A §3 | `behind`, `back_skip` | each missing name lies behind a named hole; "no" within one program |
| B §4 | `1 of 14 that fits`, `widest` in the JSON | names the one step where it gets wide |
| B §2 | `By.onlyTests`, `interceptor`, `nameOnly` | the rules that must be `wide` |
| B §7 step 5 | "run both side by side, 0 lines differ" | right test for the 7.1 reader |

Leave out: B's `Fits`, `Flow`, `grounded` and `together_iff`; A's `edited` as the normal path; C's new fields in core types.

## 4. "Ask the compiler, not the text": the attack
1. **It is weakest when an agent needs it.** Go gives no object for a package that does not compile: `go list -export` printed an empty path for it [run]. The middle of an edit is the normal state.
2. **It answers the rarer question.** 146 of 261 searches in blind sessions were "who uses X" [E: agents-1]. That is the source question.
3. **It does not fix the width.** The object files reach one blob of about 1,940 functions from most starts [E: go-1].
4. **It is not complete either.** A closure call is only `R_CALLIND`. Lean's compiled code loses inlined functions, 5 cases [E: lean-2, lean-3]. So a "no" needs a union.
5. **173 of 191 against 139** counts forms that the same author wrote, 128 of the 191. On real runs Mitos missed 12 of 4,386 functions, all from `init` [E: go-1].

| | Holds? | Costs | Code does not compile | Left to our rules |
|---|---|---|---|---|
| **Go** | Half. Direct calls, "this type became an interface" (`R_USEIFACE`), "this method is asked for" (`R_USEIFACEMETHOD`) are there [run] | Needs `-l`, so all is built again: raft 234 packages, 10.8 s and 109 MB, then 0.5 s after an edit [run]. The format is internal to Go | Nothing for that package. The source reader stays the only one | which function a stored value is, `linkname`, C, names of parameters, all broken code |
| **TypeScript** | Hardly. No stage knows what runs. The checker knows names, declared callees and what fits | Move to 7.1. Old `C.prototype.m` in JavaScript is lost [E: ts-1] | Works: a file with a syntax error gave the same names and the same "fits" [run, one file] | where values go, getters, implicit calls, Proxy, and one fixed sentence: "if no value has another type than the checker says" |
| **Lean** | Yes, as a union of kernel term and compiled facts | About 85 lines read all of Lean in 0.6 s [E: lean-1]. Two traps: `.ir` files exist only with the module system (my project has none [run]), and loading extensions **ran the project's `initialize`** [run]: read the raw entries | Old or no `.olean`: stays a hole, as today | what an elaborator reads, 15 C functions that call back |

**Two graphs, or a kind on each link? One graph, and the kind is there already: `rel`.** A `Query` is a table of wires, a `Part` says for each relation whether it read it, a hole belongs to one relation (`cli/Mitos/Ledger.lean`, `Walk.lean`). In `J/two.lean` [run, today's core, no change]:
- one ledger with `uses` (source) and `runs` (compiled), two queries: `other` leads to `closed` in the first and not in the second;
- without the compiled part only the second question opens: "nobody read `runs` in p";
- a part with `read := []` adds links and promises nothing. So a source that is known to be incomplete can help a YES and never makes a "no".

Two graphs would need two stores, two sets of names and a rule for joining answers. `lean.toml` already has `states`, `computes`, `proves`, `names`, so "what runs" in Lean is a choice of wires.
**One trap:** if two incomplete sources both say "I read `runs`", the core believes each. The reader must join them and then promise once.

**Verdict:** keep the two questions, and print which one was answered. Use the compiler's facts in the product for Lean, and for TypeScript through 7.1. For Go use them in tests now. In the product only if that test finds misses in real code that a rule cannot repair cheaply.

## 5. Too many names
All three put weak names into a group. **None sees the largest cause.** `uses` takes all with the same signature, in all directions, and prints *their* users as users of the name.
- Shown [run, `J/ts1`]: `z` calls only `a2`. `mitos uses noop` says COMPLETE, "4 use a.noop **directly**", `z` among them. `mitos ask z --to noop` says NO. The two answers contradict each other.
- In Go too [run, `J/go1`]: `onlyX2` calls `X2{}.Run()` and is listed as a direct user of `X1.Run`.
- TypeScript compiler: 7 of 29 lists have about 2,300 names [E: ts P1]. 7 × 2,300 is about 16,100 of the 16,291 wrong ones. So **about 99% is this one rule** [I].
- Go, from C's stored facts [run, `J/g.py`]: these siblings add users for 713 of 2,539 methods in etcd and 1,309 of 2,590 in Prometheus. There the mean list is 18.1, and 8.4 with only the interface above.

The smallest answer, in this order:
1. **Users of a sibling stand apart, as a count:** "3 use it; 2,300 use something with the same signature, which has to change with it only if you change the signature". `asked` and `others` are split already in `directOf` (`cli/Cli/Direct.lean`). No theorem gets weaker, since nothing is removed. "Same signature" is not needed for "can it go".
2. **A module that goes into an `any`:** no `uses` link to each export (`readers/ts/code.ts:157`). A link to the one name if it is written, else one hole.
3. **More than 10 targets is `wide`** (C). Without these, the mean forward answer falls from 332 to 134 names in Prometheus, 407 to 329 in etcd, 60 to 56 in raft, but the medians hardly move [run, `J/w.py`, 300 names each]. So it helps the long answers only.
4. **One program** for each question.
Do not cut in silence. Each of these is a line with a count.

## 6. The order of work
| # | Step | Win, evidence | Known by |
|---|---|---|---|
| 1 | **`uses`: users of siblings apart**, "directly" only for the name itself. Text and JSON, no reader | about 99% of the wrong names in TypeScript's lists; half of the methods in Prometheus | `J/ts1`, `J/go1` as tests; the 29 questions of the project `typescript` |
| 2 | **Small wrong answers, one PR each.** Go: the loop in `folders` (`testonly.go:131`), an error if files of the repository lose their bodies, `init`. Lean: `export`/`extern`, `initialize`. TypeScript: the module in `any` | a hang; the only misses in 4,386 real functions; all 7 wrong names on Lean's own source | the cases exist in `lang/` and in the Lean report |
| 3 | **`Asked` as key**, one for each reader | 1957. A README costs nothing, now 10 to 18 s. Checking costs 30 to 160 ms [E: data-3] | the table of data-3 |
| 4 | **The reply**: missing / wrong / next, grades, rule ids beside the links, near names | 9 to 31 wrong operations per question set get a word [E: agents-1] | blind trial, old against new. No gain: take the words back, keep the grades |
| 5 | **TypeScript reader on 7.1**, first names and direct calls beside the old one, then the rest | tsc is 9 times faster on Renovate [E: ts-1]. The win for a reader is not measured | line by line on Hono and Renovate. Stop if it differs without a reason |
| 6 | **One program for each question** (`skip`) | 1963. Fewer names from a `main`, see section 8 for the 36% | the example of 1963 |
| 7 | **The compiler as judge in tests**: Go relocations against our direct links; the 116 node kinds and 31 cases of `getContextualType`; Lean's lists of attributes. Mentions (C step 2) go in here, for tests of Go and for text | a form nobody listed becomes a red test. `linkname` was found so, 47,000 names in 9 s [E: go-1] | it must find the known misses of step 2 if they are put back |
| 8 | **Speed, by measuring again.** The table (Renovate 2.5 to 0.35 s a question, Argo CD 0.44 to 0.09 [E: data-1]), then Go's libraries from export data (about 3.9 s for 7.9, one run) | only what is still slow after 3 and 5 | same digest of the facts |

**Falls away:** A 3 (old facts; at most an experiment for broken code, replayed on single edits and on TypeScript). A 7 and C 4 in their size: write sentences only for what no compiler knows. B 5 and 6. B 7 and C 8 (Go by package, about 3,000 lines) until step 8 shows a need. For Lean no table: its files are the store.

## 7. The owner's asks that the evidence does not support as asked
1. **Two groups, "proved" and "possibly wrong": no.** Two different doubts (missing, wrong) do not fit into one pair. COMPLETE and OPEN were just such a pair, and a search followed in 13 of 21 and 10 of 12 cases [E: agents-1]. And "proved" would stand on readers that are only tested. Lean's kernel deserves the word for one sentence: "if all below stays the same, X is accepted again".
2. **More proofs on CSLib and Mathlib: no.** The proved checker prevents 0 of 27 issues, and Mathlib saves one line [E: proofs-1]. All theorems of the three designs that I compiled need neither.
3. **Interface from what agents needed: yes, with a limit.** What they ask is measured. That a better answer makes them more right is not: right answers did not go up in any trial.
4. **Binary data: partly.** Good for size and for repeated questions. It wins nothing of the wait after an edit, and for Lean it is the wrong thing.
5. **Methods of proved compilers: not now.** The one useful pattern, "check the result", is in `Answer` already. What helped were the lists and outputs of ordinary compilers.
6. **A shape that prevents the gaps: mostly no.** By their own count each design prevents 6 of 26. Most others are missing rules, and the shape makes them visible.
7. **Dogfood, and the languages as coverage projects: yes.** It found the best items here. But learning a language's abstractions by *asking Mitos* did not work well: grep and reading were better for lists and comments [E: go-1, ts-2].

## 8. Wrong, or stronger than the evidence
- **A and C, "a `main` reaches 34 / 36% fewer names".** That is a sum over all programs. In Argo CD one tool (8,008 to 389) makes 7,619 of the 11,785. The other nine lose about 17% together.
- **A, "0 of 62 commits".** 11 of the 20 Prometheus commits and 26 of the 43 raft ones change no link at all, so they test little. A says that commits are not edits; its step 3 rests on them all the same.
- **A, "facts: Lean's kernel", B, "the terms that Lean's kernel checked".** True for "rests on", misleading for "leads to".
- **A, `edited_true`:** proves a hole over everything. A says so.
- **B, 1965 "prevented"** was not run. **B, `library.go:39`** is an empty line; `formats` is line 38.
- **C, "nobody uses it, it can go", "missing: none by the facts" for a project that does not compile:** too strong. Its own trial left 36 lines unexplained after half a statement.
- **ts-1, "7.1 has all 20 functions":** they exist. That they answer the same is not shown. "9 times faster" is tsc, not a reader.
- **ts-1, one wrong NO of 150:** the same listener calls 97% of Renovate's functions "maybe".
- **go-1, "98% reached"** is `cmd/compile`. In etcd the median forward answer has 12 names, in Prometheus 9 [run]. Width is a problem of some starts, not of all.
- **go-1, "the cache is free":** not with `-l`, see section 4.
- **lean-1, "exact answers in files":** exact without what was inlined. The report says so later.
- **`cli/readers/README.md:193`** ("TypeScript 7 has no type checker that a program can ask") and the comment in `Cli/Reader.lean` are out of date.

## 9. What I checked
| # | Claim | Result |
|---|---|---|
| 1 | Getter behind an interface, TypeScript | prints HIT, Mitos says NO: **true** |
| 2 | `ResponseController` with `FlushError` | HIT, NO: **true** |
| 3 | Lean `extern`/`export`, `initialize` | the program prints `HIT init` and 42; NO twice: **true** |
| 4 | Import that starts with "/" hangs | 0.2 s without, stopped at 15 s with it; the loop is in `testonly.go:131`: **true** |
| 5 | Object files hold `R_USEIFACE`, `R_USEIFACEMETHOD` | **true**. No call to `closed` from `if debug` |
| 6 | No object for broken Go | **true** for the broken package. Packages that import it: not tried |
| 7 | TypeScript 7.1.2 is `latest`, `isTypeAssignableTo` works | **true**, in both directions of a structural pair, also with a syntax error |
| 8 | A module in an `any` uses each export | **true**, and `ask` then says YES in 1 step |
| 9 | `uses` mixes in the users of siblings | **true**, TypeScript and Go |
| 10 | Theorems of A, B, C | all 7 files compile against today's core, no `sorry`, only the three standard axioms or fewer |
| 11 | C: 19 of 1,221 sources are 26% (etcd), 135 of 809 are 66% (Prometheus) | **true** on its files |
| 12 | One ledger carries both questions | **true** with today's core |
| 13 | Lean's `exportAttr`, `externAttr` and init attributes can be read | **true**, but my way of loading ran the initializer |
| 14 | `read: true` is a constant in both readers | **true** (`main.go:101`, end of `main.ts`) |

**Not checked:** the 191 and 182 cases, the listener, the 0.6 s for all of Lean, bug B with GOROOT, all times on Renovate and Argo CD, any trial with agents. The 99% in section 5 is arithmetic on rounded counts. `J/g.py` guesses from the package which names belong to the repository.
