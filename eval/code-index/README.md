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
- `compiler_oracle.py`, `compare.py`, `score_calls.py`, `score_uses.py`, `trace_today.py`: the checks.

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

## Agents

Two tasks, one agent for each cell, all four answers right.

| Task | Search only | With `mitos-code` |
|---|---|---|
| Argo CD: the 20 calls that reach `Server.Get` | 2 calls, context +15k tokens | 2 calls, +18k |
| Mitos: the 16 declarations that use `resolve` | 7 calls, +47k | 4 calls, +27k |

So fewer tokens are **not shown** in general. The answers of `mitos-code` were short, but the agents read
the source again to check them. One run each is too few to rank the two.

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
scip-go index --output argo.scip ./...                      # in the checkout, 3 minutes
scipfacts argo.scip <checkout> > a.tsv                      # 4 s
(cd <checkout> && goimpl ../a.tsv > ../facts.tsv)           # 8 s
mitos scan --repos argo.tsv --out scan
lake --dir run build mitos-code
mitos-code --repo argo-cd --rev <commit> --git <checkout> --facts facts.tsv \
  --snapshot scan/snapshot.jsonl callers reposerver/repository/repository.go:652
```

The Go files need a module with `github.com/scip-code/scip/bindings/go/scip` v0.10.0 and
`golang.org/x/tools`. Each is its own `main`.
