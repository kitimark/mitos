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
- **[Owner]** Adopt the [evidence snapshot architecture](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/docs/architecture.md).
  Keep existing capabilities and formal guarantees. Backward compatibility is unnecessary.
- **[Owner]** Deliver the [shared query contract, CLI and JSON](#application-interfaces)
  in Phase 4. Add MCP next and a local web explorer later.
- **[Owner]** Use [Mitos's own Lean sources](#lean-source-investigations) to test
  dependency analysis during Phase 4. Learn which investigations help maintainers
  and AI coding agents. Keep the Go trace and existing guarantees intact.
- **[Repo]** "Mitos maps how repositories relate (package dependencies, API calls, deployment
  wiring) as a graph in which every edge carries its evidence and the assumptions it rests on"
  (`README.md`). Extractors, including ones AI agents write for a team's own conventions, are
  accepted only with machine-checked proofs.
- **[Repo]** The [current resolver](../core/Mitos/Core/Spec/Rules.lean) follows the rules of one table, and the
  [Go rules](../core/Mitos/Core/Spec/Rules/Go.lean) match a requirement to a module directly. The
  [rules of a target](../core/Mitos/Core/Spec/Rules/Binding.lean) follow a binding that
  [DeployBinding](../examples/acme/Plugins/DeployBinding.lean) reads from a small YAML form.

## Questions a maintainer should be able to answer

1. **[Owner]** Which API does this feature or component call?
2. **[Owner]** Which service serves that API?
3. **[Owner]** Where is that service's source code?
4. **[Repo]** Who depends on this module, and why does the relationship appear? (#1246)
5. **[Proposal]** What could break, through every hop, if I change this? The core defines this
   as `ImpactCorrect`, reverse reachability (`core/Mitos/Core/Spec/Rules.lean`).
6. **[Proposal]** Which other repositories may this pull request affect?
7. **[Owner]** Which Lean modules and proofs should I inspect before changing a
   definition or upgrading a dependency? What evidence connects them?

Every answer names the repository, commit, path and byte span of each fact it rests on.

## Application interfaces

**[Owner]** People and tools should get the same answers from the same evidence.

| Order | Interface | Outcome |
|---|---|---|
| [Phase 4](phase-4.md#shared-query-contract-cli-and-json) | [Shared query contract](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/docs/architecture.md#shared-query-contract), CLI and JSON | Read a trace or dependency query at the terminal or consume its versioned result with `--json`. Both expose the same evidence and uncertainty. |
| Next | Model Context Protocol (MCP) | Let agents query the same snapshot and follow evidence through structured tool results. Reuse Phase 4's semantics and test cases. |
| Later | Local web explorer | Browse repositories, follow a trace and inspect the source spans, assumptions and gaps behind each relationship using the same contract. |

## Where each piece stands

The baseline is [5b4bcb62](https://github.com/kitimark/mitos/tree/5b4bcb6217ac9a82fdfb0c3626667870ec097433),
before [Phase 4](phase-4.md). The last column is what `main` had with its work. The commands that it names went with the old `mitos` (#1686). The
[results](../reports/phase-4-results.md) measure it.

| Capability | Baseline | With Phase 4 |
|---|---|---|
| Pinned scan and offline queries | `scan`, `providers`, `consumers`, `explain` and `verify` on saved graphs | The same questions, `graph` and the check against Git over one [evidence snapshot](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/run/README.md#the-snapshot-format), each as text or JSON |
| GoMod, GoImport, GoEnv and GhaUses | [Accepted plugins](../examples/acme/Plugins) | All four proved again on typed observations. They [match independent readers](../reports/phase-4-extractors.md) on every file of the 13 pins |
| Go import links | Exact matches to module declarations | Exact matches stay, and a package has a kind of key of its own. An import below a module root is unresolved (#1318) |
| File role and coverage | File selection and recorded skips | Each file has a [role](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/run/README.md#file-roles-and-exclusions), test code answers no trace, and each answer names the gaps that reach it |
| Call, contract, registration and definition | No end-to-end query | [`mitos trace`](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/run/README.md#where-does-a-grpc-call-go) follows a client that is made and used in one block of one function. That is 17 of the 481 calls in production code of the pins. At each of the others the answer warns that a call may stand there, and at most of them it names the clients that the file imports (#1674) |
| Deployment | No extracted service bindings | One scoped YAML form with both ends anchored. No pinned repository has it |
| Reverse impact | `ImpactCorrect` in the [core](../core/Mitos/Core/Spec/Rules.lean) | The same guarantee. `mitos impact` asks it of Lean imports alone. A command for the other relations and PR checks remain future work |
| Lean source analysis | None | [LeanImport](../examples/acme/Plugins/LeanImport.lean) reads the imports of a file, and `mitos imports` says which files can provide each one in each Lake build context. `mitos impact` and `mitos path` follow them. Declarations and proofs are open (#1392) |

## Lean source investigations

**[Owner]** Start with pinned Mitos, Mathlib and Batteries. Use the
[three investigations](../reports/lean-source-study.md) to test how well the shared
contract explains a resolver edit, a library upgrade and a change to an extractor
obligation. Show the source behind each step and distinguish possible impact from
a demonstrated failure.

**[Repo]** The [architecture](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/docs/architecture.md#lean-source-analysis) keeps
compiler diagnostics separate from admitted evidence. Use CLI text and JSON first.
After Phase 4, test the same questions through MCP and compare agents with and
without Mitos. Measure answer quality before claiming a productivity gain.

## Client-to-server tracing

**[Repo]** The [trace design](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/docs/architecture.md) starts at a call site. Show the operation, compatible handlers, the selected
environment's configured target and the source that supports each answer. Keep the
candidates visible when the destination is unknown. Configuration cannot prove what ran.

### Phase 4

**[Repo]** The [architecture](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/docs/architecture.md) explains why two registrations,
one shared definition and two conflicting targets must remain distinguishable.
The [exit criteria](phase-4.md#exit-criteria) cover the first complete trace, missing
evidence, conflicting bindings, occurrence coverage and exact retraction.

### Proposed tracing extensions after Phase 4

**[Proposal]** Expand the supported cases while retaining the same evidence requirements.

1. Follow wrappers from Kubernetes storage to etcd. Pin matching client sources
   separately when vendored files are excluded. Extend feature and component queries
   by establishing which call sites each includes.
2. Add HTTP literal methods, paths and hosts, then templates, router mounts and
   OpenAPI declarations. Two hosts serving the same path remain alternatives until
   URL or configuration evidence selects one.
3. Expand deployment support to Kubernetes, Helm, Compose and Dockerfile conventions.
   Review each model and its independent cases before widening claims.

Broader Go and proto import linking, reusable rule libraries, additional GhaUses YAML
forms, extraction from JSON and TOML files, Maven and languages beyond the Lean pilot
remain future work.
Incremental runs must agree with a full scan before replacing it.

### What the proofs must preserve

**[Repo]** [`Anchored`](../core/Mitos/Core/Obligations.lean) ties a key to a contiguous
source span. `CompleteWrt` covers kind and identity. The [resolver specification](../core/Mitos/Core/Spec/Rules.lean)
also governs unresolved requirements, assumptions, status and retraction.

**[Repo]** The [Phase 4 plan](phase-4.md#formal-guarantees) requires reviewed models, independently authored
cases and pinned repositories that exercise those models. Prove new link rules in Lean.
Prove that the parts of a composite name belong together before deriving it. Keep the
original spans. Prove coverage of each supported occurrence before claiming to list every
call. Preserve all supported derivations, even when two handlers live in one repository.
The display may group or rank results. Retracting an assumption must never create an edge key.

### Acceptance cases across phases

| Case | Expected result |
|---|---|
| Kubernetes probes a pod with `/grpc.health.v1.Health/Check` | Identify the RPC. Leave the destination unresolved without evidence connecting the pod and port to a service. |
| A fixture switches a binding between two services, then removes it | The configured destination changes, then becomes unresolved. Both compatible handlers remain visible. |
| Kubernetes storage calls `KV.Get` | Trace the client wrapper to `/etcdserverpb.KV/Range` and the etcd registration and handler. If the matching client source is missing, report that gap. |
| Two calls in one function reach the same route | Show both call sites and their distinct byte spans. |
| A computed HTTP method could select different handlers | Resolve the method from source evidence or leave it unknown. Never default an unreadable method to GET. |
| Two routes match and one loses its supporting assumption | The surviving candidate was already present. Its status may change. |
