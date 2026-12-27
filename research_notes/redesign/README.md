# Mitos from first principles

Written on 27 Dec 2026 against `main` at `b9fee9a`. [`cli/`](../../cli/) has steps 1 and 3 of it, beside the old system.
Nothing old is replaced yet. [`Sketch.lean`](Sketch.lean) has the types and the proofs, and compiles with Lean alone.
[`ARENA.md`](ARENA.md) says how four designs were compared and what came from which. This one replaces the first draft,
which came last.

**Short answer.** Prove how facts are joined, not how files are read. Each language's own tool writes *links* between names,
and also writes what it could not read. A question is a table of steps, and one small proved walk answers all of them. An
answer says "complete, given these readers" or "open, because of these holes". The first question is: *I changed this file.
What has to build or run, and does a pull request run it?*

## Principles

1. **Join with proofs. Read with the best tool, and name it in the answer.**
2. **Silence is a hole.** A unit that nobody read, or that changed since, opens the answer. A dead end is
   shown, not dropped.
3. **A reader earns trust.** Its "I missed nothing" counts only after a second tool has checked it for that relation.
4. **Questions, protocols and languages are data.** None of them adds a proof.
5. **Languages meet only at names that both sides share**, such as `/repo.Service/Generate`.
6. **The search is not trusted.** A small check accepts what it found.
7. **Do not repeat a build or `rg`.** Agents already do both well.
8. **Each step has a stop rule, written before the test.**

## Why

| Measured | So |
|---|---|
| The proved readers are right, and a trace can start from 17 of 481 production gRPC calls. 322 lines over Go's type checker gave 219 of 219 in Argo CD | Readers are tools, named in the answer |
| scip-go missed 163 of 1,289 implementations in silence. `.ilean` has 67% of the compiled uses in code | A reader has to earn "complete", and text is checked against it |
| Agents recheck a list that does not say whether it is complete | The verdict comes first |
| Agents found 109 of 109 places without a list of uses | "Every use of X" is not a product |
| Three costly misses were in things that nobody had built | `checks` is the first question |

## Shapes

| Shape | Key types | Verdict |
|---|---|---|
| Proved readers (today) | `Model.Holds`, `CompleteWrt` | Each form of code costs a model, a plugin and proofs. The missing calls need types, so this ends in proving a type checker |
| Tool facts in today's rule table | `Step` with functions, `Table.Ok`, closed `Question` | Works, and is the nearest rival. Each table still owes proofs, and a relation changes the spec |
| Rules as logic clauses, any engine, a proved audit | `Rule`, `Derives`, `AuditOk` | Can say more. More to build and to explain. **The fallback** if a real question needs a join that a walk cannot follow |
| A ledger of every place where a name is written | `Claim`, `settled` | Its text check is kept. Its product is the list of uses |
| Live language servers | `Ask → IO (List Place)` | Cannot say what is complete, and joins no repositories |
| **Ledger of links, and a walk** | `Link`, `Hole`, `Report`, `Step`, `ask` | **Chosen** |

## The design

```text
source ─ reader (Go, Lean, CI table …) ─ links + holes ─ admit ─ ledger ─ ask ─ page ─ text, JSON, MCP
                                                    question: a table of steps ┘
```

| Module | Owns | Knows about |
|---|---|---|
| Readers, one program each | running one tool, and the spelling of its names | the form of links and reports |
| `Ledger` | links, holes, reports, admission, age | nothing |
| `Index` | lookup by one end of a link | Ledger |
| `Walk` | what "reachable" means | Ledger |
| `Answer` | the check, `complete`, the doubts, dead ends, the text check | Walk, Index |
| `Questions` | tables of steps | names of relations |
| `Show` | text and JSON, with a size limit | Answer |
| `mitos` | Git, sandbox, cache | all of them |

- **A unit** is what a reader runs on, such as one Lake package. The list of units comes from the build tool alone.
- **One report counts for each unit and relation.** Two readers are merged, and the holes of both stay.
- **After an edit** a report lapses, its links go, and the unit is open until it is read again.
- **`mustLead`** names the points of a question that have to lead on. "No check builds this file" is then an answer, and not an
  empty list.

## Proved, trusted, tested

**Proved in the sketch**, with only the three standard axioms:

| Theorem | Says |
|---|---|
| `ask_sound` | An answer is true if the links on it are, whatever the holes |
| `ask_complete` | Given only the reports that the answer names, and the list of units, nothing is left out |
| `complete_iff` | A whole answer says "complete" exactly when nothing that the readers left possible adds a hop |
| `withdraw_exact` | Without some links, the ways left are those that did not use them |
| `search_passes` | The check never refuses the search, so each question gets an answer |
| `text_accounts` | Where links are spelled in the source, a plain text scan replaces the trust in "I missed nothing" |
| `report_refuted` | One true link that is neither given nor under a hole shows that a report is false |

**Trusted:** that links are right, each tested report, the list of units, the meaning of each relation, and Lean. A wrong
link makes a wrong answer. `text_accounts` does not help where no name is written, such as a Lean instance or `simp`.

**Tested only:** each reader against a second tool, and the printed forms.

## What changes for the owner

| Today | Then |
|---|---|
| Readers are accepted only with machine-checked proofs | Trusted by name, tested, with their holes. A proved reader is still welcome |
| Compiler data is never a premise (`docs/architecture.md`) | It is the usual premise. Reading runs the project's toolchain, so other people's code is read in the sandbox. A query runs nothing |
| `confirmed` needs a single value | `complete`, for lists and for "none" too |
| An AI's word can open and never close | Kept |

## First use: agents that change Mitos

`mitos checks <changed files>`. The sketch was run on the tree **from before** each of the three misses, starting at the files
that the change touched outside the package that broke ([`trial/`](trial/)):

| Miss | Named by the sketch |
|---|---|
| `eval/score` after a change to the `GoMod` model (#1461) | `lake --dir eval/score build` |
| `mitos-refute` in #1527 | `lake --dir eval/mutants test` |
| the mutant case in #1656 | `mitos-mutants`, nightly only |

Of 108 recent commits that change Lean files, 62 get one or two of nine checks and 22 get seven or eight. One has a file that
leads to no check. The four runs took 7 s together.

**Limits:** imports come from a pattern and the CI rows were typed by hand. It names the command and not the file that breaks.
Paths written in text were not read. For the 22 wide changes it says little more than "run everything".

## Step 1, as built

The owner said yes on 27 Dec 2026 to the smaller claim, tried first on Mitos's own source. [`cli/`](../../cli/) has the command
line tool, the skill and `setup`. On the trees from before the three misses it names the file that broke:

| Miss | Check | Place of the broken file in its list |
|---|---|---|
| #1461 | `lake --dir eval/score build` | 2 of 6 |
| #1527 | `lake --dir eval/mutants test` | 1 and 3 of 27 |
| #1656 | the snapshot mutant cases, nightly only | 1 of 13 |

It takes about a second. It also runs on Batteries, Aesop and Cslib without a table, and says that it cannot read Mathlib's.

**A small trial with agents** (the change of #1656, on the tree from before it, two agents for each side, one model). All four
found the same broken files. The two with the tool used 103,500 tokens on average, and the two without it 133,500. The two
without it also found nightly steps that the tool's `COMPLETE` had left out. That fault is fixed for programs that Lake built, and
[open for scripts](../../cli/IMPROVEMENTS.md). **So the tool does not find more when an agent is asked this question.** It
also did not help ten agents that had an ordinary task and were not told about it: [all ten were right](TRIAL.md), and those with
the skill used 10% more tokens. A text search could find what broke there. A task where it cannot is the next test.

## Step 3, begun: `mitos ask`

The owner asked for it on 27 Dec 2026, with two limits: configuration is TOML and Lean only, and a project can write an extension
in Lean and prove it. gRPC is the first wiring. It is four rows and a reader over Go's type checker, and **nothing in `Mitos/` knows
it**, which was the test. All 219 production calls of Argo CD lead to the right operation and handler.
[How to use it and what is proved](../../cli/README.md).

## Another language, another protocol

A language is a reader that writes `calls` and `can-be`. A protocol is an agreed name, with `sends` and `serves`. The sketch has a
Go client that reaches a TypeScript server with the same steps. Each pair of language and protocol still needs a small
recogniser for its generated code.

## Today's systems

| System | Then |
|---|---|
| `core`: rules, modules, responder, their proofs | Replaced by the modules above, after step 4 |
| `core`: snapshot, spans, checks against Git | Kept in spirit: a ledger file for each reader and unit, at pinned blobs |
| `core`: JSON | Kept for as long as it is the smallest way to a tested form |
| `examples/acme`: `GoGrpcStub`, `ProtoRpc`, `GhaUses`, `GoEnv`, `DeployBinding` | Run as readers, or deleted once a tool answers the same question |
| `examples/acme`: `GoGrpcClient`, `GoGrpcConn`, `GoGrpcServer`, `GoImport`, `GoMod`, `LeanImport` | Retire when a tool does at least as well on their labels |
| `gate`: acceptance, lint, cheats | Shrinks with the plugins that it accepts |
| `gate`: sandbox, workflow, CI selection, Land | Stay. The CI tables become a reader's input |
| `run`: `trace`, `impact`, `path`, `providers`, `consumers`, `explain`, `graph` | Step tables behind one `ask` |
| `eval/mutants`: 83 cases import `Spec.Rules` | The largest cost of the move. They go with the rules that they test, and a few are written for the new statements |
| `eval/oracle`, `eval/score`, corpora | Stay, as second readers and labels |
| `docs`, `plan`, `README` | Rewritten in the step that changes them |

## Order of work

| Step | Stop if |
|---|---|
| 1. `mitos checks`, with real readers for Lake and the CI tables. It also prints which of the named checks have not run on this tree | It misses one of the three cases, or a script that builds all packages is quick enough. Then ship the script |
| 2. For agents: the time to be fresh after an edit, a size limit, one MCP tool. Ordinary tasks, five agents for each cell | Median input tokens are not below plain search with answers as good |
| 3. Go and gRPC on the 481 calls, with a second tool for each relation | A complete answer is wrong and no hole can be stated for it, or under half the calls get an operation |
| 4. Move the dependency questions, and delete the old ones in the same change | A labelled answer differs and nobody can explain it |
| 5. A TypeScript or Java reader | The core has to change |
| 6. HTTP | Few routes in real code are literal enough to name |

**Breaking changes are accepted** (the owner, 27 Dec 2026: the project is experimental and nobody uses it). So a step deletes what
it replaces in the same change. Nothing is kept side by side, and no old name or file format is supported. What stays is the
labelled test data, because it shows whether the new answer is right.

**It is wrong if** most real answers are open, if agents still recheck complete ones, or if a new language changes `Walk` or
`Answer`. None of these has been measured.
