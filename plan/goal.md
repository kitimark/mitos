# The Mitos end goal

This file keeps the project's end goal and tracks how far Mitos is from it. Each phase plan
(`plan/phase-*.md`) says which part of it that phase delivers. The labels distinguish three sources.

- **[Owner]** the owner's goals and decisions, lightly edited.
- **[Repo]** already written in this repository; the file is named.
- **[Proposal]** an agent's inference, not yet agreed by the owner.

## The goal

- **[Owner]** Trace a call from client to server: for a feature or component, which API it calls,
  which service serves that API, and where that service's source code is.
- **[Owner]** Design and implement [client-to-server tracing](#client-to-server-tracing)
  independently in Mitos. Keep the formal guarantees. Do not reuse CodeGraph code, indexes,
  hints or test fixtures.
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

Implementation status as of 21 December 2026 at `d7a4c7b1`. Roadmap entries describe future work.

| Piece | State | Tracked in |
|---|---|---|
| Scan pinned repositories into an evidence graph (`mitos scan`, `mitos providers`) | Exists | — |
| Check a saved graph against Git (`mitos verify`) | Exists | #1247 (closed) |
| One-hop consumers and explanation (`mitos consumers`, `mitos explain`) | Exists | #1246 (closed) |
| Agent-written extractors behind proofs: GhaUses, GoImport, GoEnv | Exists | `plan/phase-3.md` |
| Go imports linked to the module that holds them | Phase 4 | #1311, #1312, #1316 to #1318 |
| File role: skip vendored and ignored files, test scope for tests | Phase 4 | #1315 |
| Rule library with generic theorems; GoEnv and GoImport ported | Phase 4 | #1319 to #1321 |
| Proto imports; more YAML forms for GhaUses | Phase 4 | #1322, #1323 |
| Matched, missed and extra keys per model; resolution per rule | Phase 4 | #1314 |
| Client calls, API declarations and handler registrations | Roadmap | [Tracing](#client-to-server-tracing) |
| Deployment configuration (environment, Kubernetes, Helm, Compose, Dockerfile) | Deferred by D1 of #1310 | [Tracing](#client-to-server-tracing) |
| Service bindings | The [binding example](../core/Mitos/Core/Spec/Chains.lean) is hand-written. No accepted extractor emits `binds`. | [Tracing](#client-to-server-tracing) |
| HTTP methods, path templates and router mounts | Roadmap | [Tracing](#client-to-server-tracing) |
| A query that walks client → API → service → source file | Roadmap | [Tracing](#client-to-server-tracing) |
| A command for `Affects` (question 5) | Not tracked | — |
| A pull-request check (question 6) | Not tracked | — |
| JSON and `package.json`, TOML, Maven, other source languages | Roadmap only (`reports/Lean first Mitos architecture.md`) | — |
| Incremental runs equal to a full run, and a store | Roadmap only (`plan/phase-3.md`, Deferred) | — |

## Client-to-server tracing

**[Proposal]** Start at a call site. Show the operation it requests, the compatible handlers
in the scanned sources and which service the selected environment's configuration points to.
If several services implement the same health check, the RPC name alone cannot identify the
destination. Let the reader follow each step to source and see where the evidence ends.

### Proposed order after Phase 4

**[Proposal]** Start with gRPC because several [pinned repositories](../run/repos.tsv) use it.
Phase 4's [proto work](https://github.com/kitimark/mitos/issues/1322) covers imports and
`go_package`. The following steps build on that work without expanding Phase 4.

1. **Go and gRPC.** Connect the client call to its full RPC name, the proto `service` and
   `rpc` declarations, the server registration and the handler definition. Distinguish a
   generated stub, a test double and a registered implementation.
2. **Deployment bindings.** Follow a client's configuration key through a small YAML subset
   to a service in a named environment. Anchor both ends of each binding in source and
   check them in the acceptance corpus and saved-report verification. Keep missing and
   conflicting bindings visible. Configuration alone cannot establish what ran.
3. **Trace a saved report.** From a client file and call site, show the candidate handlers,
   any configured destination, and the repository, revision, path, byte spans and assumptions
   for each step. Distinguish skipped inputs from a search that found no matches.
4. **HTTP.** Start with literal methods and paths. Add route templates, router mounts and
   OpenAPI declarations with separate evidence for each part. A matching path on two hosts
   leaves the destination open until the client's URL or configuration selects one.

### What the proofs must preserve

**[Repo]** [`Anchored`](../core/Mitos/Core/Obligations.lean) ties a key to a contiguous
source span. `CompleteWrt` covers kind and identity. The [resolver specification](../core/Mitos/Core/Spec/Resolve.lean)
also governs unresolved requirements, assumptions, status and retraction.

**[Proposal]** Give each step its own plan, an owner-reviewed model, independently authored
cases and pinned repositories that exercise it. Prove new link rules in Lean.
Prove that the parts of a composite name belong together before deriving it. Keep the
original spans. Prove coverage of each supported occurrence before claiming to list every
call. Preserve all supported derivations, even when two handlers live in one repository.
The display may group or rank results. Retracting an assumption must never create an edge key.

### Proposed acceptance cases

| Case | Expected result |
|---|---|
| Kubernetes probes a pod with `/grpc.health.v1.Health/Check` | Identify the RPC. Leave the destination unresolved without evidence connecting the pod and port to a service. |
| A fixture switches a binding between two services, then removes it | The configured destination changes, then becomes unresolved. Both compatible handlers remain visible. |
| Kubernetes storage calls `KV.Get` | Trace the client wrapper to `/etcdserverpb.KV/Range` and the etcd registration and handler. If the matching client source is missing, report that gap. |
| Two calls in one function reach the same route | Show both call sites and their distinct byte spans. |
| A computed HTTP method could select different handlers | Resolve the method from source evidence or leave it unknown. Never default an unreadable method to GET. |
| Two routes match and one loses its supporting assumption | The surviving candidate was already present. Its status may change. |
