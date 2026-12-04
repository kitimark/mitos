# Mitos

*Follow the thread across your codebase.*

Mitos maps how repositories relate (package dependencies, API calls, deployment wiring) as a
graph in which every edge carries its evidence and the assumptions it rests on. The trusted core
is written in Lean 4, and extractors, including ones AI agents write for your own conventions,
are accepted only with machine-checked proofs of Mitos-owned obligations.

## Status

As of 28 Nov 2026, with the Land update below from 3 Dec. The live view is the [milestones](https://github.com/kitimark/mitos/milestones):
each open plan row is an issue in its milestone.

| Track | State | Plan |
|---|---|---|
| Phase 0 and Phase 1 | Complete. | `plan/phase-0.md`, `plan/phase-1.md` |
| Phase 2: chains and the first real extractor | Closing. Every task is merged except P2-011's toolchain bump ([#147](https://github.com/kitimark/mitos/issues/147)): the chain resolver with its proofs, the chain mutants, the go.mod model and plugin, the differential run against `go mod edit -json`, and the nightly scorecard. The nightly has been green since 21 Nov. The milestone stays open for #147, the follow-up issues and the owner's phase review. | `plan/phase-2.md` |
| Phase 3: agent-written extractors on real repos | In planning. The draft plan and its open decisions are in [#610](https://github.com/kitimark/mitos/issues/610), and the plan PR is [#616](https://github.com/kitimark/mitos/pull/616). The scope is not approved yet. | none yet |
| Land | The workflow has landed PRs on an owner's `/land`. Automatic merging of ordinary PRs is still off. The plan tracks [workflow runs](https://github.com/kitimark/mitos/issues/297), connectors, process rules and the protocol draft. [Inspect the open Land queue](#inspect-the-open-land-queue) | `plan/land.md` |
| Watch: one Lean waiter for GitHub ([#502](https://github.com/kitimark/mitos/issues/502)) | Started. The design is merged (`tasks/502-watch/`), and the first module, P2-013, is in review ([#618](https://github.com/kitimark/mitos/pull/618)). P2-014 to P2-029 follow. | `plan/phase-2.md` |
| Mathlib adoption | In progress. Mathlib v4.36.0 is pinned in `core/`, and the proofs and the resolver spec may import it. Two files do so now: a resolver proof and the spec's `Graph.lean`. Open: the first spec statement on a Mathlib definition ([#394](https://github.com/kitimark/mitos/issues/394)) and more Mathlib in the spec and proofs ([#595](https://github.com/kitimark/mitos/issues/595)). | Gate architecture milestone |

| Path | What it is |
|---|---|
| `core/` | trusted core (Lean): facts, the line layer, extractor obligations; the plugin surface imports only `Init`/`Std`, and the proofs and the resolver spec may use Mathlib |
| `gate/` | `mitos-gate`: lint, import rule, `statements.lock`, the acceptance pipeline |
| `examples/acme/` | an example user workspace: a reviewed model and an agent-written plugin |
| `eval/cheats/` | cheat corpus the gate must reject |
| `docs/process.md` | how work is done, verified and observed |
| `plan/`, `tasks/`, `ops/` | phase plans, task files, run logs |
| `reports/`, `research_notes/` | the research behind the design |

Quick start: see `docs/process.md`, section 6.

## Inspect the open Land queue

From a trusted checkout of Mitos, with the pinned Lean toolchain, Python 3, jq, GNU timeout and a GitHub CLI that supports `gh api --paginate --slurp`, run the following commands.

```sh
lake build mitos-gate
.claude/scripts/land.sh queue --limit 5
```

Omit `--limit 5` for the full view. Land scans all open PRs before applying the display limit. It omits PRs with no visible request or uncertainty. The first qualifying owner-account `/land` in an unbroken sequence sets the FIFO place. Each request needs a single eligible exact-head review already visible at the time of the command. A later approval cannot change which review that command refers to. A later objection still goes to the owner. Repeating a qualifying request keeps its place. A new request after a hold or later owner speech takes a fresh place.

Land reads issue comments, submitted reviews and inline review comments. An inline comment can speak only once its parent review is submitted. GitHub can omit the last edit time of an owner review summary. When its order cannot be established, the row links the review for manual inspection. A pending CI run keeps the request in line. A confirmed merge conflict or a verified current CI failure moves it to the manual rows. Protected and spec paths always require the owner. Conflicting spec labels, edited evidence and incomplete reads need manual inspection. Merged and closed PRs disappear on the next read. GitHub keeps their conversation, reviews and checks.

Before merging manually, confirm who requested and independently reviewed the exact change, the intended head and base, and the current GitHub checks. A plain comment has no creation-head field. A submitted approval under the opener's account cannot establish who reviewed the work. A comment-only review records no approval. Deleted comments and approvals cannot be reconstructed from this view. It needs no queue label, author claim, model name, CodeRabbit result, capture archive or ledger.

Only the `queue` form is read-only. The older numeric `land.sh <pr>` command and the existing Actions workflows have their own behavior. Posting `/land`, editing a command, or changing a label can wake existing automation. Running the view requires none of those actions. [Current workflow](.github/workflows/land.yml) · [Repository merge rules](docs/process.md)

## Read the existing hook and workflow

As of 3 Dec 2026, an ordinary PR can have independent review and a green `gate` while its automated merge remains on hold. Check the review and CI against the PR’s current head SHA. The hook can report `review-history-unavailable` when required review history is missing or when a later `/land` supersedes an earlier approval and its creation head is unknown. The reader can see that later command in its verified archive even after the comment is deleted. The workflow checks the full queue. Its ordinary path makes a read-only decision. Manual merges follow the [repository’s merge rules](docs/process.md). [Ordinary rollout and release checks](tasks/819-ordinary-cutover.md#verify-the-release-evidence)

In a native GitHub stack, review and check each PR at its own head. Merging the bottom PR moves the next layer to `main`. To compare a reviewed head with the commit that landed, run the following with both commits available locally.

```sh
git rev-parse "${reviewed_head}^{tree}" "${landed_commit}^{tree}"
```

Matching tree IDs establish identical tracked contents. Commit IDs, review records and CI runs belong to their respective revisions. For example, PR #861’s head `c64cba7` and its merged commit `d2e72d0` both have tree `798496a`. The opening workflow captures same-repository PRs when they first open against `main`. A bottom stack layer opened against `main` can qualify. Retargeting an upper layer preserves its original opening. The planned [#855 observation](https://github.com/kitimark/mitos/issues/855) uses a fresh standalone ordinary PR. [Stack rules](.agents/skills/kitimark-mode/references/stacks.md) · [PR #861](https://github.com/kitimark/mitos/pull/861)
