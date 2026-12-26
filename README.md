# Mitos

*Follow the thread across your codebase.*

Mitos maps how repositories relate (package dependencies, API calls, deployment wiring) as a
graph in which every edge carries its evidence and the assumptions it rests on. The trusted core
is written in Lean 4, and extractors, including ones AI agents write for your own conventions,
are accepted only with machine-checked proofs of Mitos-owned obligations.

## Status

The live view is the [milestones](https://github.com/kitimark/mitos/milestones):
each piece of work is an issue in its milestone.

| Track | State | Plan |
|---|---|---|
| Phase 0 and Phase 1 | Complete. | [Milestone 1](https://github.com/kitimark/mitos/milestone/1?closed=1) |
| Phase 2: chains and the first real extractor | Complete (milestone closed 30 Nov): the chain resolver with its proofs, the chain mutants, the go.mod model and plugin, the differential run against `go mod edit -json`, and the nightly scorecard. | [Milestone 2](https://github.com/kitimark/mitos/milestone/2?closed=1) |
| Phase 3: agent-written extractors on real repos | Complete. GhaUses, GoImport and GoEnv all merged. GoEnv found 891 environment reads. They remain unresolved because the graph has no environment provider. See the [pilot report](reports/phase-3-pilot.md) for the 13-repository results and rule DSL requirements. | [Milestone 11](https://github.com/kitimark/mitos/milestone/11?closed=1) · [Writing a plugin](docs/plugin-author.md) |
| Phase 4: evidence snapshots and a Go gRPC trace | The planned work is in `main`. `mitos trace` follows a Go gRPC call to its servers and its configured target. Queries read a saved snapshot offline, and all but `mitos imports` give the same proved answer as text or JSON. The [results](reports/phase-4-results.md) say what it finds and misses, and [where each exit criterion stands](reports/phase-4-results.md#against-the-exit-criteria). MCP is next. | [Plan](plan/phase-4.md) · [Architecture](docs/architecture.md) · [Interfaces](plan/goal.md#application-interfaces) · [Milestone](https://github.com/kitimark/mitos/milestone/20) |
| Lean source analysis | `mitos imports`, `mitos impact` and `mitos path` follow the imports of Lean files, and match the hand labels. Uses of declarations and proofs are open in [#1392](https://github.com/kitimark/mitos/issues/1392), outside Phase 4. | [Cases](reports/lean-source-study.md) · [Impact pilot](reports/lean-impact-pilot.md) · [Plan](plan/phase-4.md#lean-source-pilot) |
| Land | An owner `/land` squash-merges the PR once its required checks pass. [How Land works](docs/land.md) | [Milestone 5](https://github.com/kitimark/mitos/milestone/5) |
| Mathlib adoption | Complete (milestone closed 23 Dec). Mathlib and CSLib v4.37.1, with the Batteries that Mathlib pins, are pinned in `core/`. Every Lean file, `gate-test/` included, may import them (`lake exe mitos-gate imports --policy`), and `mitos-gate` links them. The first spec statement on a Mathlib definition, `WellFormed.injOn` on `Set.InjOn`, landed with [#394](https://github.com/kitimark/mitos/issues/394). The plugin surface counts UTF-8 bytes with Batteries' `String.utf8Len` ([#659](https://github.com/kitimark/mitos/issues/659)). | [Milestone 12](https://github.com/kitimark/mitos/milestone/12?closed=1) |

| Path | What it is |
|---|---|
| `core/` | trusted core (Lean): facts, the line layer, extractor obligations; every file may use the pinned libraries |
| `gate/` | `mitos-gate`: lint, import rule, manifest check, the acceptance pipeline |
| [`run/`](run/README.md) | `mitos` [scans](run/README.md#how-a-scan-runs) pinned repositories with all plugins, saves the evidence and answers queries from it |
| `gate-test/` | `lake test`: the test driver `mitos-test` and its Lean suites, which `mitos-gate` never imports |
| `examples/acme/` | an example user workspace: a reviewed model and an agent-written plugin |
| `eval/cheats/` | cheat corpus the gate must reject |
| `docs/process.md` | how work is done, verified and observed |
| [`docs/plugin-author.md`](docs/plugin-author.md) | the corpus format and the brief of a plugin author |
| [`plan/`](plan/goal.md) | The [client-to-server tracing roadmap](plan/goal.md#client-to-server-tracing), current capabilities and phase plans. Issues track the work. |
| `reports/`, `research_notes/` | the research behind the design |

## Scan repositories

From the repository root after [Linux setup](docs/process.md#4-local-setup),
scan the sample into a new directory. The scan saves its evidence in one file,
`results/snapshot.jsonl`.

```sh
lake build mitos-gate
lake --dir run build mitos
export PATH="$PWD/run/.lake/build/bin:$PATH"
mitos scan --repos run/repos.tsv --out results
```

### Who declares a dependency on gRPC?

In five minutes, find the consumers, trace one match to both manifests
and decide whether the evidence shows Argo CD deployed gRPC. You can
work offline with just `mitos` and the saved snapshot. If you only know the
repository name, [find the module path](run/README.md#read-the-real-sample-by-provider)
with `mitos providers`.

```sh
mitos consumers google.golang.org/grpc --snapshot results/snapshot.jsonl
mitos explain argo-cd grpc --snapshot results/snapshot.jsonl
```

Both answers cover every file of the scan, so they list Go imports beside
the `go.mod` lines. To see the two manifests alone, add
`| grep -A2 'requires Go module declaration'` to the second command. Use the
module path for `consumers` and the two repository names in arrow order for
`explain`.

<details>
<summary>Check your answer and the limits of the evidence</summary>

The nine consumers are argo-cd, etcd, gh-cli, go-redis, grpc, kubernetes,
prometheus, traefik and zap. grpc is on its own list because its examples and
tools are modules of their own. The [root manifests](run/pinned-pairs.tsv) of
six of them declare it, those of go-redis, grpc and zap do not. In `argo-cd -> grpc`, the
same 22 bytes start at offset 5428 in Argo CD's `go.mod` and 7 in
gRPC's. Offsets start at zero. The declarations match. Whether Argo CD
deployed gRPC and which version it used remain unknown.

The scan could not read 29 paths: 15 links and 14 files that are too large. The
answer counts each once for every extractor that asked for it, which gives 85.
`explain` also counts 11,216 references of Argo CD that have no provider, and
`mitos graph` lists them.

</details>

[Check the source lines at both commits](run/README.md#read-the-real-sample-by-provider),
[follow a gRPC call](run/README.md#where-does-a-grpc-call-go) or [verify a saved snapshot](run/README.md#verify-a-saved-snapshot).
For a smaller example, [try two local repositories](run/README.md#local-example).
