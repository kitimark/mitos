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
| Phase 3: agent-written extractors on real repos | Complete. GhaUses, GoImport and GoEnv all merged with acceptance records. GoEnv found 891 environment reads. They remain unresolved because the graph has no environment provider. See the [pilot report](reports/phase-3-pilot.md) for the 13-repository results and rule DSL requirements. | `plan/phase-3.md` |
| Phase 4 | Planned. Trace Go gRPC calls and inspect dependencies offline. CLI text and JSON share one query contract and the same Lean guarantees. MCP follows Phase 4. | [Plan](plan/phase-4.md) · [Architecture](docs/architecture.md) · [Interfaces](plan/goal.md#application-interfaces) · [Milestone](https://github.com/kitimark/mitos/milestone/20) |
| Lean source analysis | Planned alongside Phase 4. Use Mitos's own sources to investigate imports, change impact and proof dependencies. The initial study is diagnostic. | [Cases](reports/lean-source-study.md) · [Plan](plan/phase-4.md#lean-source-pilot) |
| Land | An owner `/land` squash-merges the PR once its required checks pass. [How Land works](docs/land.md) | [Milestone 5](https://github.com/kitimark/mitos/milestone/5) |
| Watch: one Lean waiter for GitHub ([#502](https://github.com/kitimark/mitos/issues/502)) | Dropped on 14 Dec. The pure Lean modules under `gate/MitosGate/Watch/` were removed unused, and the IO shell and the switch-over, P2-022 to P2-029, will not be built. Its design is in git history and on #502. | [Milestone 6](https://github.com/kitimark/mitos/milestone/6?closed=1) (closed) |
| Mathlib adoption | Complete (milestone closed 23 Dec). Mathlib and CSLib v4.37.1, with the Batteries that Mathlib pins, are pinned in `core/`. Every Lean file, `gate-test/` included, may import them (`lake exe mitos-gate imports --policy`), and `mitos-gate` links them. The first spec statement on a Mathlib definition, `WellFormed.injOn` on `Set.InjOn`, landed with [#394](https://github.com/kitimark/mitos/issues/394). The plugin surface counts UTF-8 bytes with Batteries' `String.utf8Len` ([#659](https://github.com/kitimark/mitos/issues/659)). | [Milestone 12](https://github.com/kitimark/mitos/milestone/12?closed=1) |

| Path | What it is |
|---|---|
| `core/` | trusted core (Lean): facts, the line layer, extractor obligations; every file may use the pinned libraries |
| `gate/` | `mitos-gate`: lint, import rule, manifest check, the acceptance pipeline |
| [`run/`](run/README.md#how-a-scan-runs) | `mitos scan` scans pinned repositories with all plugins and writes dependency evidence |
| `gate-test/` | `lake test`: the test driver `mitos-test` and its Lean suites, which `mitos-gate` never imports |
| `examples/acme/` | an example user workspace: a reviewed model and an agent-written plugin |
| `eval/cheats/` | cheat corpus the gate must reject |
| `docs/process.md` | how work is done, verified and observed |
| [`plan/`](plan/goal.md) | The [client-to-server tracing roadmap](plan/goal.md#client-to-server-tracing), current capabilities and phase plans. Issues track the work. |
| `reports/`, `research_notes/` | the research behind the design |

## Scan repositories

From the repository root after [Linux setup](docs/process.md#4-local-setup),
scan the sample into a new directory. The last two flags designate 13 Go
manifests for the report views and check the 20 expected repository pairs.

```sh
lake build mitos-gate
lake --dir run build mitos
export PATH="$PWD/run/.lake/build/bin:$PATH"
mitos scan --repos run/repos.tsv --out results \
  --pinned examples/acme/Models/GoMod/Corpus --expect run/pinned-pairs.tsv
```

### Who declares a dependency on gRPC?

In five minutes, find the consumers, trace one match to both manifests
and decide whether the evidence shows Argo CD deployed gRPC. You can
work offline with just `mitos` and the saved report. If you only know the
repository name, [find the module path](run/README.md#read-the-real-sample-by-provider)
with `mitos providers`.

```sh
mitos consumers google.golang.org/grpc --report results/graph.json
mitos explain argo-cd grpc --report results/graph.json
```

Check the view says `13 designated files`. Without `--pinned` the view
can also include Go imports. Use the module path for `consumers` and
the two repository names in arrow order for `explain`.

<details>
<summary>Check your answer and the limits of the evidence</summary>

The [six declaring consumers](run/pinned-pairs.tsv) are argo-cd, etcd,
gh-cli, kubernetes, prometheus and traefik. In `argo-cd -> grpc`, the
same 22 bytes start at offset 5428 in Argo CD's `go.mod` and 7 in
gRPC's. Offsets start at zero. The declarations match. Whether Argo CD
deployed gRPC and which version it used remain unknown.

The 30 skipped paths concern the full scan. The five unresolved
references shown for Argo CD are a sample of 290 with no assigned
provider in that view.

</details>

[Check the source lines at both commits](run/README.md#read-the-real-sample-by-provider)
or [verify a saved report](run/README.md#verify-a-saved-report).
For a smaller example, [try two local repositories](run/README.md#local-example).

## Read the PR-state hook

The status hook lists up to 30 open PRs with GitHub check state, conflicts and owner comments. It does not decide which PRs can land.

In a native GitHub stack, review and check each PR at its own head. Merging the bottom PR moves the next layer to `main`. To compare a reviewed head with the commit that landed, run the following with both commits available locally.

```sh
git rev-parse "${reviewed_head}^{tree}" "${landed_commit}^{tree}"
```

Matching tree IDs establish identical tracked contents. Commit IDs, review records and CI runs belong to their respective revisions. For example, PR #861’s head `c64cba7` and its merged commit `d2e72d0` both have tree `798496a`. The opening workflow captures same-repository PRs when they first open against `main`. A bottom stack layer opened against `main` can qualify. Retargeting an upper layer preserves its original opening. The planned [#855 observation](https://github.com/kitimark/mitos/issues/855) uses a fresh standalone ordinary PR. [Stack rules](.agents/skills/kitimark-mode/references/stacks.md) · [PR #861](https://github.com/kitimark/mitos/pull/861)
