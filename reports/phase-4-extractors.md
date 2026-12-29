# The Phase 3 extractors after the move to typed observations

[#1363](https://github.com/kitimark/mitos/issues/1363) · [The comparison](../eval/oracle/README.md) (Whole repositories) · [Phase 3 pilot](phase-3-pilot.md)

GoMod, GoImport, GoEnv and GhaUses moved to typed observations, file roles, the rule table and snapshots in Phase 4. This
compares what they read today with readers that share no code with Mitos, on every file of the 13 pinned repositories. One
scan, on 26 December 2026, with Mitos at `c237228c`. Nothing runs it again.

**Nothing is missing, extra or in the wrong place: 185,256 observations are the same on both sides.** So are the 2,512
edges, the 182,261 references without an answer and the 37 queries that were asked. All that Phase 3 read and Mitos no
longer reads is in files that the file policy leaves out.

## What was compared

| | By the other reader | By Mitos | Different |
|---|---:|---:|---:|
| `go.import`, with its alias and byte | 177,393 | 177,393 | 0 |
| `go.env-read`, with its byte | 803 | 803 | 0 |
| `go.module` | 124 | 124 | 0 |
| `go.requirement`, with its version | 5,804 | 5,804 | 0 |
| `go.replace` | 359 | 359 | 0 |
| `gha.uses` | 773 | 773 | 0 |
| Go files, with the role or why they are not read, for each of the two Go extractors | 28,872 | 28,872 | 0 |
| `go.mod` and workflow files | 247 | 247 | 0 |

- **The readers** are Go's own parser, `go mod edit -json` and the vendored L4YAML, as in the corpora of the models. The file policy
  is written a second time, in Go.
- **A planted error shows.** With one import cut from the snapshot and the role of one file changed, the program names both.
- **Read in part:** Go 1.24.7 refuses the syntax of 4 files of gopls that are written for a later Go. Its parser gives
  their imports, and could miss a read of the environment after the place that it refuses.

## What changed since Phase 3

The [pilot](phase-3-pilot.md) read every `.go` file. With that rule the same Go parser gives the pilot's counts, 194,696
imports and 891 reads, and each row of its table of repository pairs. Its graph file itself was not opened again. The file
policy (#1409, #1438) explains the whole difference:

| Role, or why the file is not read | Files | Imports | Reads | Edges from imports |
|---|---:|---:|---:|---:|
| Source | 13,140 | 84,999 | 483 | 1,124 |
| Test | 8,968 | 85,207 | 313 | 745 |
| Example | 507 | 2,427 | 7 | 114 |
| Generated | 1,129 | 4,760 | 0 | 73 |
| **Read today** | **23,744** | **177,393** | **803** | **2,056** |
| Under `vendor` | 4,461 | 16,182 | 55 | 201 |
| Under `testdata` | 576 | 464 | 0 | 1 |
| Name starts with `_` or `.` | 75 | 657 | 33 | 1 |
| **Read in Phase 3** | **28,856** | **194,696** | **891** | **2,259** |

- **No pair of repositories is lost.** The 203 edges that went are copies of dependencies in Kubernetes (201), one file of
  gh-cli and one of grpc. All 49 pairs have other evidence. The 456 edges between `go.mod` files are the same.
- **The same 773 workflow references and 5,928 module lines.** `go.replace` adds 359 observations, and no edge rests on them.
- **The exceptions of the models** ([#983](https://github.com/kitimark/mitos/issues/983),
  [#985](https://github.com/kitimark/mitos/issues/985), [#997](https://github.com/kitimark/mitos/issues/997)) stand in the
  corpora as before. None occurs in these repositories: no import has an escape, and no read has a parenthesis or a shadowed `os`.

## Queries

`mitos --json` against a join of what the other readers found, with every declaration, rule, scope, status and edge:

| Query | Result |
|---|---|
| `graph` | 124 declarations, 2,512 edges in 49 pairs, 11 of them a repository with itself, 182,261 references without an answer |
| `providers` | The same 124 declarations. 65 have no consumer |
| `explain` for the 20 [designated pairs](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/run/pinned-pairs.tsv) | Each has the edge between its two root `go.mod` files. 15 have imports too, as in the pilot |
| `explain` of etcd, grpc, kubernetes, tailscale and traefik with itself | Evidence inside one repository stays, such as 253 references in etcd |
| `explain grpc argo-cd` | No answer for the turned pair, and 10,327 references counted |
| `consumers` of a module that two files declare (`github.com/cli/cli/v2`) | Both declarations, no consumer |
| `consumers` of `github.com/spf13/cobra/doc`, `KUBECONFIG` and `actions/checkout@v4` | No declaration, and the 7, 19 and 12 references, each unresolved |
| `consumers` of `google.golang.org/grpc`, `github.com/spf13/cobra`, `fmt` and a name that is not there | No difference |

## What was not measured here

- **The proofs.** CI accepts every plugin with `--paranoid` on each push to `main`, and it did at `c237228c`.
- **An empty result.** `Score.GoImport.run_empty` and `Score.GoEnv.run_empty` prove that a file without the literal
  has no observation. Their full scans (`goenv-bench observe`, `goimport-bench observe`) agreed: of 23,391 distinct files, 22,926 have no
  `Getenv` or `LookupEnv` and 2,373 no `import`, and the worker of each ended well with nothing found. Both wrote the same snapshot as above.
- **A failed worker** is no empty result: `Score.LiteralBench.failed_distinct`, and the suites `Execution` and `Graph` of `run/`.
- **Reverse impact through a repository in between** is `ImpactCorrect` in the contract `rules`, with ten mutant cases. No rule of these
  four extractors goes through a third repository, so the pins have no such edge, and no command asks for the impact of a Go module yet.
- **Conflicts.** No reference on the pins has two providers. The program's own test has one.

## Repeat it

```sh
mitos scan --repos run/repos.tsv --out results
mitos graph --snapshot results/snapshot.jsonl --json > graph.json
eval/oracle/refresh.sh --pins run/repos.tsv results/clones results/snapshot.jsonl graph.json
```

The comparison took 23 s with all 37 answers, on 4 cores.
