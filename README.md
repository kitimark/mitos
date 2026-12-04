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
| Land | The owner inspects requests on open PRs and merges manually on GitHub. [Inspect the open Land queue](#inspect-the-open-land-queue) | `plan/land.md` (historical track) |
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

From a trusted checkout of Mitos, with the pinned Lean toolchain, Python 3, jq, GNU timeout, and a GitHub CLI that supports `gh api --paginate --slurp`, run the following commands.

```sh
lake build mitos-gate
.claude/scripts/land.sh queue --limit 5
```

Omit `--limit 5` for the full queue. This read-only preview orders open PRs by the GitHub ID of their first qualifying owner comment whose entire body is `/land`. A second `/land` on the same head keeps the place. A later `/hold` withdraws it, and a fresh `/land` re-enters behind peers. Other conversation has no command meaning. The limit applies after the scan. PRs with no visible request are omitted. Merged and closed PRs disappear on the next scan, with their comments and checks retained on GitHub. A failed inventory or a change detected between repeated reads suppresses all ranks.

Only comments created strictly after **2026-12-04 14:00:00 UTC** are eligible. This fixed boundary starts the preview and excludes older requests even on its first run. The view reads the repository owner's account identity, native issue comments, source-branch activity and relevant PR events. The last observed source-branch update must identify the listed head. If one visible head event is timestamped at or after the branch update, it can confirm that update when both records identify a force push to the same commit. The owner command must follow both timestamps. Contradictory or ambiguous head events leave the PR unranked. A deletion or restoration needs a later branch update, and a fresh command must follow any retarget, close/reopen or draft-state transition. Incomplete or ambiguous evidence is surfaced as a wait or manual row.

Ordinary, protected and spec PRs enter the same FIFO with the same native owner command. The owner applies `spec-approved` in GitHub when the required CI gate calls for it. Land uses the result of that gate. A Land rebase needs fresh checks on the candidate and requires no label reapplication. The preview shows the observed PR head and required gate result. A pending check retains the place. A confirmed conflict or current CI failure leaves the line.

The preview fetches GitHub data with GETs. It stores no accepted head, and a rank confers no merge authority. Repeated reads cannot recover deleted events or prove which head the owner saw when typing. Equal REST creation and edit times have only second precision. If a hold is deleted or edited into ordinary prose, a still-visible earlier request can reappear. The owner still merges manually. The offline replacement worker exercises a separate activation boundary, durable head binding, local Git replay and simulated merge receipts. [Design, test command and production prerequisites](tasks/land-owner-command.md) · [Retired numeric and hosted writers](tasks/land-writer-retirement.md)

The private GitHub exercise provides workflows for testing a source rebase and a rebase-merge on synthetic PRs. The templates are staged outside this repository’s active workflows. [Lab setup, cases and provider limits](labs/land/README.md)

## Read the PR-state hook

The hook reports up to ten PRs. It can show `owner-review #N head SHA` or a reason that needs attention. The owner checks the full queue separately. On protected rows the hook still reads the Provenance record and applies the owner and spec controls. Its ordinary evidence reader can report `review-history-unavailable` while the separate queue displays a current owner command. The record workflow continues to capture PR-local evidence. [Consumer inventory](tasks/land-open-pr-queue.md#existing-consumers-and-retirement-boundary)

In a native GitHub stack, review and check each PR at its own head. Merging the bottom PR moves the next layer to `main`. To compare a reviewed head with the commit that landed, run the following with both commits available locally.

```sh
git rev-parse "${reviewed_head}^{tree}" "${landed_commit}^{tree}"
```

Matching tree IDs establish identical tracked contents. Commit IDs, review records and CI runs belong to their respective revisions. For example, PR #861’s head `c64cba7` and its merged commit `d2e72d0` both have tree `798496a`. The opening workflow captures same-repository PRs when they first open against `main`. A bottom stack layer opened against `main` can qualify. Retargeting an upper layer preserves its original opening. The planned [#855 observation](https://github.com/kitimark/mitos/issues/855) uses a fresh standalone ordinary PR. [Stack rules](.agents/skills/kitimark-mode/references/stacks.md) · [PR #861](https://github.com/kitimark/mitos/pull/861)
