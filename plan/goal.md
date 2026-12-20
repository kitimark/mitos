# The Mitos end goal

This file keeps the project's end goal and tracks how far Mitos is from it. Each phase plan
(`plan/phase-*.md`) says which part of it that phase delivers. Each line is marked by its source:

- **[Owner]** the owner's words, from the project chat on 20 December 2026, lightly edited.
- **[Repo]** already written in this repository; the file is named.
- **[Proposal]** an agent's inference, not yet agreed by the owner.

## The goal

- **[Owner]** Trace a call from client to server: for a feature or component, which API it calls,
  which service serves that API, and where that service's source code is.
- **[Repo]** "Mitos maps how repositories relate (package dependencies, API calls, deployment
  wiring) as a graph in which every edge carries its evidence and the assumptions it rests on"
  (`README.md`). Extractors, including ones AI agents write for a team's own conventions, are
  accepted only with machine-checked proofs.
- **[Repo]** The resolver joins requirements to provisions, and chains such as "config key →
  deployment → service → repo → HTTP operation" (`reports/Lean first Mitos architecture.md`).

## Questions a maintainer should be able to answer

1. **[Owner]** Which API does this feature or component call?
2. **[Owner]** Which service serves that API?
3. **[Owner]** Where is that service's source code?
4. **[Repo]** Who depends on this module, and why does the relationship appear? (#1246)
5. **[Proposal]** What could break, through every hop, if I change this? The core defines this
   as `Affects`, reverse reachability (`core/Mitos/Core/Graph.lean`).
6. **[Proposal]** Which other repositories may this pull request affect?

Every answer names the repository, commit, path and byte span of each fact it rests on.

## Where each piece stands

As of 20 December 2026 at `0c597aa`.

| Piece | State | Tracked in |
|---|---|---|
| Scan pinned repositories into an evidence graph (`mitos scan`, `mitos providers`) | Exists | — |
| Check a saved graph against Git (`mitos verify`) | Exists | #1247 (closed) |
| One-hop consumers and explanation (`mitos consumers`, `mitos explain`) | In code, issue open | #1246 (milestone 19) |
| Agent-written extractors behind proofs: GhaUses, GoImport, GoEnv | Exists | `plan/phase-3.md` |
| Go imports linked to the module that holds them | Phase 4 | #1311, #1312, #1316 to #1318 |
| File role: skip vendored and ignored files, test scope for tests | Phase 4 | #1315 |
| Rule library with generic theorems; GoEnv and GoImport ported | Phase 4 | #1319 to #1321 |
| Proto imports; more YAML forms for GhaUses | Phase 4 | #1322, #1323 |
| Matched, missed and extra keys per model; resolution per rule | Phase 4 | #1314 |
| Binds chains (a deploy repo binds a client's key to a service) | Spec only: one hand-written example in `core/Mitos/Core/Spec/Chains.lean`; no extractor emits `binds` | — |
| Client calls: where code calls an HTTP or gRPC API | Not tracked | — |
| API providers: proto `service` and `rpc`, OpenAPI, server routes | Not tracked | — |
| Deployment and config providers: env, Kubernetes, Helm, compose, Dockerfile | Deferred by D1 of #1310 | — |
| A link rule for API names, such as path templates | Not tracked; the link-rule table of #1311 is where it would go | — |
| A query that walks client → API → service → source file | Not tracked | — |
| A command for `Affects` (question 5) | Not tracked | — |
| A pull-request check (question 6) | Not tracked | — |
| JSON and `package.json`, TOML, Maven, other source languages | Roadmap only (`reports/Lean first Mitos architecture.md`) | — |
| Incremental runs equal to a full run, and a store | Roadmap only (`plan/phase-3.md`, Deferred) | — |

## Proposed order after Phase 4

**[Proposal]** gRPC is the shortest path to the owner's goal, because Phase 4 brings a proto
lexer (#1322) and several pinned repositories use gRPC. In order:

1. Proto `service` and `rpc` lines as providers, and Go gRPC client calls as requirements.
2. A deploy-config layer (a YAML subset) that emits `binds` facts, so a client reaches a service
   through its deployment.
3. A query that walks from a client file to the service's source file, with each hop's evidence.
4. HTTP: client calls and server routes or OpenAPI, with a link rule for path templates.

Each step needs an owner-reviewed model, pinned repositories that exercise it, and its own plan.
