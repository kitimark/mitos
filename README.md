# Mitos

*Follow the thread across your codebase.*

Mitos maps how repositories relate (package dependencies, API calls, deployment wiring) as a
graph in which every edge carries its evidence and the assumptions it rests on. The trusted core
is written in Lean 4, and extractors, including ones AI agents write for your own conventions,
are accepted only with machine-checked proofs of Mitos-owned obligations.

## Status

As of 28 Nov 2026, with the Land update below from 3 Dec and the Phase 3 and Watch updates from 14 Dec. The live view is the [milestones](https://github.com/kitimark/mitos/milestones):
each piece of work is an issue in its milestone.

| Track | State | Plan |
|---|---|---|
| Phase 0 and Phase 1 | Complete. | [Milestone 1](https://github.com/kitimark/mitos/milestone/1?closed=1) |
| Phase 2: chains and the first real extractor | Closing. Every task is merged except P2-011's toolchain bump ([#147](https://github.com/kitimark/mitos/issues/147)): the chain resolver with its proofs, the chain mutants, the go.mod model and plugin, the differential run against `go mod edit -json`, and the nightly scorecard. The nightly has been green since 21 Nov. The milestone stays open for #147, the follow-up issues and the owner's phase review. | [Milestone 2](https://github.com/kitimark/mitos/milestone/2?closed=1) |
| Phase 3: agent-written extractors on real repos | In progress. The runner, P3-007, merged on 12 Dec ([#1116](https://github.com/kitimark/mitos/pull/1116)). | `plan/phase-3.md` |
| Land | An owner `/land` squash-merges the PR once its required checks pass. [How Land works](docs/land.md) | [Milestone 5](https://github.com/kitimark/mitos/milestone/5) |
| Watch: one Lean waiter for GitHub ([#502](https://github.com/kitimark/mitos/issues/502)) | Dropped on 14 Dec. The pure Lean modules under `gate/MitosGate/Watch/` were removed unused, and the IO shell and the switch-over, P2-022 to P2-029, will not be built. Its design is in git history and on #502. | [Milestone 6](https://github.com/kitimark/mitos/milestone/6?closed=1) (closed) |
| Mathlib adoption | In progress. Mathlib v4.36.0, Batteries and CSLib v4.36.0 are pinned in `core/`. Every Lean file, `gate-test/` included, may import them (`lake exe mitos-gate imports --policy`), and `mitos-gate` links them. Open: the first spec statement on a Mathlib definition ([#394](https://github.com/kitimark/mitos/issues/394)) and more Mathlib in the spec and proofs ([#595](https://github.com/kitimark/mitos/issues/595)). | Gate architecture milestone |

| Path | What it is |
|---|---|
| `core/` | trusted core (Lean): facts, the line layer, extractor obligations; every file may use the pinned libraries |
| `gate/` | `mitos-gate`: lint, import rule, `statements.lock`, the acceptance pipeline |
| `gate-test/` | `lake test`: the test driver `mitos-test` and its Lean suites, which `mitos-gate` never imports |
| `examples/acme/` | an example user workspace: a reviewed model and an agent-written plugin |
| `eval/cheats/` | cheat corpus the gate must reject |
| `docs/process.md` | how work is done, verified and observed |
| `plan/` | each open phase's goal, exit criteria, scope rulings and pilot brief; the work itself is in issues |
| `reports/`, `research_notes/` | the research behind the design |

Quick start: see `docs/process.md`, section 4, Local setup.
[Find consumers and verify a dependency with the graph CLI](run/README.md).

## Read the PR-state hook

The status hook lists up to 30 open PRs with GitHub check state, conflicts and owner comments. It does not decide which PRs can land.

In a native GitHub stack, review and check each PR at its own head. Merging the bottom PR moves the next layer to `main`. To compare a reviewed head with the commit that landed, run the following with both commits available locally.

```sh
git rev-parse "${reviewed_head}^{tree}" "${landed_commit}^{tree}"
```

Matching tree IDs establish identical tracked contents. Commit IDs, review records and CI runs belong to their respective revisions. For example, PR #861’s head `c64cba7` and its merged commit `d2e72d0` both have tree `798496a`. The opening workflow captures same-repository PRs when they first open against `main`. A bottom stack layer opened against `main` can qualify. Retargeting an upper layer preserves its original opening. The planned [#855 observation](https://github.com/kitimark/mitos/issues/855) uses a fresh standalone ordinary PR. [Stack rules](.agents/skills/kitimark-mode/references/stacks.md) · [PR #861](https://github.com/kitimark/mitos/pull/861)
