# Experiment: a code index next to Mitos's own facts

This branch never merges. It asks whether Mitos can answer "what is related to this?" for any code by
taking names from an existing index and proving only the links, instead of proving a reader for each
form of source code.

## What is here

- `run/CodeIndex/Table.lean`: one rule table for **any list of protocols**. `table_ok` shows that it is
  well-formed, so `Proofs.rules_correct` gives soundness, completeness, exact sources and exact gaps.
- `run/CodeIndex/Protocols.lean`: gRPC as one `Protocol` value. It uses the rows of the accepted
  `GoGrpcStub` plugin as they are. `answers_exact` states what the resolver then guarantees.
- `run/CodeIndex/Facts.lean`, `run/CodeIndexMain.lean`: the fact file and the `mitos-code` driver.
- `scipfacts.go` (SCIP), `goimpl.go` (Go's type checker), `ileanfacts.py` and `LeanOracle.lean` (Lean):
  the sources of facts. Each answer names those that it rests on.
- `compiler_oracle.py`, `compare.py`, `score_calls.py`, `score_uses.py`, `trace_today.py`,
  `agents.py`, `score_agents.py`: the checks.

No file of `core/`, `gate/` or the models changed. The theorems have no `sorry` and use the standard axioms.

## Results, one run each

Argo CD at `94037c4d4e1a`, Mitos at `b9fee9a`, scip-go 0.2.10.

| Question | Mitos today | With the index |
|---|---|---|
| Argo CD: production gRPC calls traced to an operation | 1 of 219 | 219 of 219 |
| Argo CD: calls with their handler method | not measured | 219 of 219, one each |
| Mitos: what depends on `Impl.Rules.resolve` | 48 modules named, 8.0 KB | 20 declarations, 1.5 KB |
| Time of one query | 0.5 s | 3 to 6 s Go, 0.8 s Lean |

The 219 are generated client methods called outside `test/`, mocks and generated files. Two calls of
the health client of grpc-go are not among them.

What checks this other than the index:

- **The compiler.** `compiler_oracle.py` renames every generated client method and lets the Go compiler
  list what breaks. It found 342 places. The index has all 342.
- **gopls.** For all 92 operations, the handler is its only implementation outside generated code,
  mocks and tests.
- **Git.** 122 of 335,287 named Go places do not spell the name of their symbol. A query that would
  print such a place refuses.

What the checks found wrong with the indexes:

- **scip-go leaves out 163 of 1,289 implementations (13%)**, and adds none that is wrong. With scip-go
  alone 60 of the 219 calls had no handler. They stopped, and none got a wrong one. `goimpl` fills this in.
- **`.ilean` has 67% of the compiled uses in code and 43% in proofs**, since it has only what the source
  names. With the pairs of the compiled environment it has all, by construction.

## Go without scip-go

`gofacts.go` writes every Go fact from Go's type checker, so scip-go, `scipfacts` and `goimpl` are not needed.
On Argo CD it gives the same 342 client uses, and the same operation and handler for all 219 calls.

- **Places.** Of 430,503 places that scip-go uses, 418,401 are the same. The other 12,102 are imports and
  type parameters, which no rule reads. All 335,253 named places spell their name.
- **Time, warm, three runs:** 9 s, against 17.5 s for the three steps with scip-go (6 s for scip-go alone).
- **Reach.** Given the path of `gitops-engine` too, it reads all but 14 files, and not all but 124.
- **Why scip-go leaves out implementations.** With `--skip-tests` it has 1,296 of the 1,298 method pairs, and
  1,133 without. So the likely cause is that a package and its test variant have different types for one name.

## Mitos itself: what a change touches

`replay.py` takes 270 commits of `main` (2026-12-12 to 12-26, each with 2 to 20 files that still exist) and asks,
for each of the 1,839 changed files, whether a link leads to another file of the same commit.

| Link | Changed files |
|---|---|
| a Lean use | 674 (37%) |
| no Lean use, but one file names the other's path | 833 (45%) |
| neither | 332 (18%) |

This is an upper bound on what links can find. It uses the links of today, and it does not count the files that
a link would name needlessly. A mistake of `ileanfacts.py` had left out `gate/` and `gate-test/`, which are the
folders that change most. It now reads `srcDir`.

## Names that a change leaves behind

`deadnames.py` asks which docs, comments, tests and mutant cases still mention a Lean name or a file that a change
removes. It reads source text, so it needs no build. One change takes about 2 s, and 399 commits of `main`
(2026-12-12 to 12-26) take about 50 s.

**Result: not worth a check.** 112 commits removed a name or a file, and 1,689 mentions were left. 1,648 are in task
notes, run records, reports, plans and data pinned to an old commit. One reader judged the other 41, in 17 commits:

- None is a clear mistake. They are example paths in tests, comments that say what a thing replaced, and labels
  about an old commit.
- 34 are still on `main`. The other 7 went with later changes. One of them, a fixture that names
  `gate-tests.py`, went in a cleanup of rules for scripts that are gone (#1497).
- `--unknown` lists full names that nothing declares, whoever removed them. All 157 outside history and pinned
  data are names that tests or docs made up, or limits of the parser, or already in the 41.

The replay sees only what was merged. Reviewers did find dead names inside pull requests, and those versions are
squashed away, so it does not show how much earlier the check would have found them.

## Agents

`agents.py` gives fresh agents the same question with search only, with today's Mitos, or with
`mitos-code`. Each starts near 3,000 tokens, with a one-line system prompt and Bash. Five runs for each
cell, and all 45 answers were exactly right. Input tokens over all model calls, median (range):

| Question | Search | Mitos today | `mitos-code` |
|---|---|---|---|
| the 20 calls that reach `Server.Get` | 35,952 (15,807-42,137) | 49,814 (37,915-71,275) | 24,081 (13,100-29,704) |
| the 3 calls that reach `GenerateManifest` | 13,038 (9,104-21,934) | 15,999 (15,140-23,968) | 7,423 (7,105-8,611) |
| the 16 declarations that use `resolve` | 284,276 (155,563-367,273) | 115,677 (94,713-144,233) | 40,041 (36,281-62,101) |

Limits: three questions, all of a kind that this tool answers. The ranges of the first overlap. The Go
keys come from the compiler alone (`compiler_oracle.py` with one method). The key of the third comes from
the same compiled data as the tool's facts. Building the index is not counted. An earlier trial with one
run each, in agents that started near 58,000 tokens, was mixed: context grew by 18k against 15k for search
on `Server.Get`, and by 27k against 47k on `resolve`.

## What is unproved or missing

- That a tool's facts are true. That is an assumption of each answer, by design.
- That a Go file which does not spell a method's name cannot change an answer (`Scan.about`). This is what
  lets an answer be `confirmed` although 124 Go files, mostly the module `gitops-engine`, are not indexed.
- `confirmed` needs one value, so it says nothing about a list of callers. `core` has no status for "this
  list is complete".
- The driver, the parsers of the fact file and the choice of what to print.
- Which process answers a call. The handler is the implementation, and several servers can register it.
- Links between repositories, other protocols, and a method called through an interface of its own.
- `Question` is closed, so the table borrows `destination` and `source`.

## Run it

```bash
scip-go index --output argo.scip ./...                      # in the checkout, 6 s warm, 3 minutes the first time
scipfacts argo.scip <checkout> > a.tsv                      # 4 s
(cd <checkout> && goimpl ../a.tsv > ../facts.tsv)           # 8 s
mitos scan --repos argo.tsv --out scan
lake --dir run build mitos-code
mitos-code --repo argo-cd --rev <commit> --git <checkout> --facts facts.tsv \
  --snapshot scan/snapshot.jsonl callers reposerver/repository/repository.go:652
```

The Go files need a module with `github.com/scip-code/scip/bindings/go/scip` v0.10.0 and
`golang.org/x/tools`. Each is its own `main`.
