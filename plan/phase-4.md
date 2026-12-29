# Phase 4 — Evidence snapshots and a Go client-to-server trace

**Goal.** Starting at a pinned Go call site, a maintainer can open a saved snapshot
offline, identify the gRPC operation, inspect compatible handlers, follow one named
environment's configuration and reach the selected source when the evidence permits.
The same snapshot answers today's repository dependency questions. One shared query
contract serves both the human-readable CLI and machine-readable JSON.

The [architecture](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/docs/architecture.md) defines the evidence and answer contracts.
This plan replaces the defaults in [the original draft](https://github.com/kitimark/mitos/issues/1310).
The [Phase 4 milestone](https://github.com/kitimark/mitos/milestone/20) tracks work and status.
The release criteria below cover the Go trace and existing capabilities. The
[Lean source pilot](#lean-source-pilot) runs in parallel. The planned work is in `main`:
the [guide of the old `mitos`](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/run/README.md) describes the commands, and the
[results](../reports/phase-4-results.md#against-the-exit-criteria) say where each criterion stands.

## Scope

Use the [independently labelled Go trace](../eval/oracle/trace/README.md) to set the
boundaries of the new core. Start with pinned repositories containing a
direct Go gRPC call, a generated client,
proto declarations, explicit server registrations and concrete handler definitions.
Support one reviewed YAML form mapping a workload's environment key to a service in
a named environment. Show where the client uses the key. Both ends of the mapping
must be anchored. Keep the implementation, examples and labels independent of CodeGraph.
Do not use its code, indexes, hints or fixtures.

**One breaking release.** Replace the worker marks, fact types, resolver, saved format
and CLI together from the user's perspective. Rescan the original pins. Keep no v1
reader, conversion path or second resolver. Follow the [trusted change process](../docs/process.md#trusted-changes)
for reviewed statements and implementation proofs. Breaking the interface
does not waive an obligation, weaken a test or make an old record valid.

**File policy.** Classify files at selection and admission. For Go, distinguish runtime,
test and example scope, exclude vendored, testdata and ignored directories from the
production view and account for exclusions. Distinguish generated clients from registered
implementations. Keep same-repository links and repeated occurrences. Preserve imports
with dotless first components. Such a name alone cannot establish standard-library status.

**Reuse first.** Follow the [library boundaries](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/docs/architecture.md#library-boundaries).
Begin with the current pins and Mitos's occurrence, admission and replay proofs.
Use a new dependency only for a demonstrated gap. The [Phase 4 audit](../reports/phase-4-libraries.md)
records what the existing proofs cover and what must still be established.

## Lean source pilot

Use Mitos to investigate its own Lean code. The pilot has separate success criteria
and does not block the Go release. Start from the [pinned study](../reports/lean-source-study.md).
Label expected occurrences, paths and gaps independently of the extractor. The study's
counts describe one revision and sample. They are unsuitable as acceptance labels.

| Stage | What a maintainer can check |
|---|---|
| 4A · Imports and Lake | Locate each explicit import by byte span and flags. Derive possible providers from the pinned package, target and source roots. Preserve ordinary and meta imports of the same name. Distinguish the gate and runner `Main` modules. Report missing or ambiguous providers. |
| 4B · Module impact | Explain alternative paths from Mitos through Mathlib to Batteries and list downstream modules of `Mitos.Impl.Rules.Resolve`. Compare with an independent traversal. Check a cycle, an isolated root, missing pins and removal of one support followed by the last. Preserve the repository view. |

**Stage 4C is no longer part of Phase 4.** The uses of declarations and proofs are in
[#1392](https://github.com/kitimark/mitos/issues/1392), and only their
[hand labels](../eval/oracle/leandecl/README.md) are in `main`.

Use the [same query contract](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/docs/architecture.md#shared-query-contract) for CLI text
and versioned JSON. Compare scope, witness IDs, evidence, verification state and gaps
in both outputs. Apply the [formal guarantees](#formal-guarantees) to every relation before accepting it.
Keep the pilot results separate from the Go oracle and dependency regression totals.

## Exit criteria

### Shared query contract, CLI and JSON

Define the [request and result types](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/docs/architecture.md#shared-query-contract)
in Lean before implementing either renderer. Keep resolution, assumptions, status,
coverage and verification claims in the shared result. Preserve the distinction
between a full snapshot and a response to one query.

- Run `trace`, `providers`, `consumers`, `explain` and graph export offline in text
  and `--json` modes. Publish the versioned response schema and examples. JSON mode
  emits one document on stdout and sends diagnostics to stderr.
- Prove that decoding the JSON encoding recovers the typed result. Check that every
  evidence reference resolves. Test both renderers against the independent labels
  for the same request and snapshot. Compare distinct values, all alternative
  witnesses, source spans, assumptions, status, coverage and unresolved reasons.
- Repeat queries to check deterministic output. Include an unused provider, an
  absent key, overlapping call sites, a missing environment and a conflicting target
  without source. Require the same conclusions and exit status in both modes.
- A valid empty or partial answer succeeds. Malformed arguments, an unreadable
  snapshot and unsupported versions fail. Check nonzero exits and structured JSON
  errors separately from unresolved answers.

### Mitos-owned JSON codec

Implement the [response codec](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/docs/architecture.md#mitos-owned-json-codec)
independently using the existing pins. Scope it to versioned query responses.

- Prove the full typed and byte round trips for successes and errors, valid
  JSON output and all bounds using the actual Mitos functions. Review the grammar
  against RFC 8259. Compare CLI output against independent labels. Check Unicode,
  exact large offsets, empty and conflicting answers, multiple supports and
  malformed input. Keep the [decoder requirements](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/docs/architecture.md#mitos-owned-json-codec)
  independent of round-trip tests.
- Check stdout framing and exit codes with an independent reader. Reject a
  mutant that drops one witness even if the surviving answer stays the same.
  Exercise exact escaping, invalid UTF-8 and duplicate keys after unescaping.
- Require the proofs for the exact functions used by the CLI before release.
  Apply the [library review process](../docs/process.md#libraries).

### Existing capabilities

| Capability | Required regression |
|---|---|
| GoMod | Recover module declarations and requirements. The designated manifests on the [13 pins](../run/repos.tsv) yield exactly the [20 directed pairs](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/run/pinned-pairs.tsv). Keep the independent Go oracle. |
| GoImport | Retain import occurrences, grouped and escaped-path cases, spans, existing exact module matches and unresolved imports under the declared file policy. Keep package and module identities distinct. |
| GoEnv | Retain supported reads, including repeated reads. With no binding they remain visible and unresolved. A same-named key in another workload cannot satisfy a read. |
| GhaUses | Retain supported workflow references, source spans, unmatched references and reviewed exceptions. |
| Queries | Scan pinned trees, then find providers including unused declarations, list consumers, explain a pair, inspect unresolved references and export the graph offline. Preserve direct and through-repository dependencies and the reverse impact theorem. |
| Verification | Check source spans independently against Git. Full replay detects an omitted observation even if all remaining bytes agree. Reject stale schemas, changed targets and mismatched records. |

Compare semantic results on the same pins with the [pilot](../reports/phase-3-pilot.md).
Account for every difference by source occurrence and policy, including excluded files.
Keep ToyRequire as an acceptance and test fixture. Preserve the existing independent
corpora, triage, sandbox limits and failure cases. Reaccept all affected plugins.

### Tracing

The independent oracle labels each question and each supporting occurrence. Require
exact agreement on the supported fixtures and **zero false unique answers**. Every step
opens the right repository, commit, path, UTF-8 byte spans and assumptions.

| Change to the case | Required result |
|---|---|
| Call the same RPC twice in one function | Two sites with distinct spans. A generated stub and a test double cannot stand in for a production registration. |
| Register two services in one repository with the same handler | Two registrations. Switching environments changes the selected service even if the definition stays the same. |
| Remove the binding | Both candidates and the operation remain. The destination becomes unresolved. |
| Keep the connection but lose the operation | Report the known target and the missing operation separately. |
| Add a second target with no source | Report the conflict even when only one complete source path remains. |
| Remove the selected registration | Keep the configured target and the other candidate. Never substitute that candidate. |
| Withdraw one of two supports for the same target | The surviving witness keeps its original key. Removing the final support leaves no selected target. |
| Skip a relevant file or encounter unsupported syntax | Show the coverage gap. A partial scan cannot establish uniqueness. |
| Splice fields from different calls or supply a target without its span | Reject the invalid evidence. |

Exercise a real pinned health probe for `/grpc.health.v1.Health/Check`. Leave the
destination open without evidence tying the pod and port to a service. Record the
revision and evidence gaps independently of the complete fixture.

### Formal guarantees

Extend the [extractor](../core/Mitos/Core/Obligations.lean), [admission](../core/Mitos/Core/Spec/Run.lean)
and [resolver](../core/Mitos/Core/Spec/Rules.lean) contracts in Lean. Preserve every property of the
[obligations](../core/Mitos/Core/Spec/Rules/Obligation.lean) under the new semantics.

- Prove anchoring of every field, grouping, file order, uniqueness, model soundness and
  completeness at occurrence granularity. Prove admission accounts for inputs, preserves
  scope and provenance and supplies unique IDs. Every answer must trace to admitted bytes.
- Prove soundness and completeness for every witness, totality and exact unresolved
  answers for each eligible question, exact assumptions, honest status and exact
  retraction. Preserve alternative witnesses without duplicates. Prove reverse impact
  equals reachability, with no duplicates in impact, unresolved keys or assumptions.
- Prove any optimized path equivalent to its reference, including order where required.
  Preserve the accepted GoEnv and GoImport absence proofs or reprove their guarantees
  for the new representation. Keep independent full-scan comparisons.
- Require adequacy counterexamples, updated mutants and acceptance of every plugin.
  Pass the [check matrix](../docs/process.md#what-runs-where), including paranoid
  acceptance and comparison, standard axioms only, and the cheat corpus. Retain
  independent model review, as [Trusted changes](../docs/process.md#trusted-changes) defines it.

### Evidence for completion

Publish matched, missed and extra occurrences per model, resolved and unresolved
answers per question, alternative supports, conflicts, false unique answers and input
gaps. Report any difference between the shared result, CLI text and decoded JSON.
Separate designated module pairs from all-file results. Include pinned replay,
elapsed time and peak memory with the run conditions. Update the CLI examples, nightly
run, benchmarks and independent checker for the same release.

## Beyond this phase

The next interface is [MCP](goal.md#application-interfaces). It will use the
tested query contract. Phase 4 ships without an MCP server or a web application.
Repeat the Lean cases through MCP. Compare runs with and without Mitos on the same
pins and task prompts, keeping the editor and search tools available in both.
Report correct locations, missed alternatives, unsupported claims, files inspected
and time to the first correct answer, with run counts and spread.

Keep typed Lean rules and factor shared lemmas from working examples. Defer a general
rule language, broad module-prefix matching, general proto import resolution, extra
workflow YAML forms and persistent indexes. The next trace follows the Kubernetes
`KV.Get` wrapper to etcd. HTTP routes, wider deployment formats and incremental
storage follow the [longer roadmap](goal.md#client-to-server-tracing).
