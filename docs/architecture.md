# Mitos architecture

This is the target for [Phase 4](../plan/phase-4.md). The [runner guide](../run/README.md)
describes the commands and report that work today.

**Scan once, keep the evidence, answer each question separately.** A dependency query
can start at a module. A trace starts at a call site in a pinned file. Both use the same
observations. A repository graph is one view of those observations.

## Why the questions have to stay separate

Suppose a client calls `/grpc.health.v1.Health/Check` through its `HEALTH_ADDR`
connection. North and South both register it, even using the same handler definition.
The production configuration names North. The following changes are independent.

| Evidence in the selected environment | Compatible registrations | Observed targets | Paths to configured source |
|---|---|---|---|
| Original configuration | North, South | North | One via North |
| No binding | North, South | Unknown | None |
| Two independent bindings to North | North, South | North | Two reasons for the same choice |
| Add a conflicting binding to West, whose code is missing | North, South | North, West | One via North. The conflict remains. |
| Remove North's registration | South | North | None. Report the missing registration. |
| Keep the connection but lose the operation | Unknown | North | None. Report the unknown operation. |

Counting complete paths would make the conflict look resolved. Counting source files
would merge the two registrations. Even without routing evidence a maintainer can open
the candidate handlers. Configuration describes intent. It cannot establish what ran.

## Boundaries

```text
trusted pins + reviewed models + file policy
                     |
            isolated extraction
                     |
           admission against Git
                     |
          immutable evidence snapshot
             /                    \
     module dependencies       call site
                               /       \
                  operation +           client connection +
                  registrations         environment bindings
                               \       /
                       compatible selections
                                |
                      handler definitions
```

### Extraction and admission

An accepted extractor recognizes occurrences in one file. Its reviewed schema specifies
the type and named parts of each occurrence. The worker returns grouped spans. Admission
reads every part from the pinned blob, checks the declared shape, order and limits, and
attaches the path, role, scope and origin from trusted inputs. A client slot and a binding
target both need anchors. A worker-supplied destination string is insufficient.

The model must relate the parts to the **same construct**. Checking each byte range alone
would allow a method from one request to be paired with a URL from the next. Prove
grouping and coverage for every supported occurrence, including repeated calls with the
same key. A composite name such as a full RPC may come from separate package, service
and method declarations. Derive it with a checked rule and retain the original spans.

Keep file content extraction independent of path. Apply the reviewed file policy at
selection and admission, even for identical blobs. Share the wire grammar and decoder
through `MitosProtocol`. The independent corpus oracle and Git checks must still be able
to catch a mistake in that decoder.

### One durable snapshot

| Record | Contents |
|---|---|
| Manifest | Format, model and rule versions, accepted record digests, repository revisions, file policy and coverage by input and model, including skips, refusals and known unsupported forms |
| Source | Snapshot-local ID, repository, commit, path, blob and role |
| Observation | Unique occurrence ID, source ID, type, scope, origin and named UTF-8 byte offsets, lengths and checked text for offline use |

Assign IDs in deterministic admission order. Filtering and retraction preserve those IDs.
A fresh scan can assign new ones. Keep indexes, witnesses, unresolved lists, status,
repository pairs and rendered reports derived. The snapshot alone supplies offline queries.
A query on a supplied snapshot must disclose that its contents have not been independently
verified unless the reader has actually established that fact.

### Typed relations in Lean

Replace the fixed [direct and bound chains](../core/Mitos/Core/Spec/Derivations.lean)
with small positive relations over observations. Each rule is a pure function with a
specification. It adds a result when its own premises hold. Avoid rules that choose a
winner because some other candidate is absent.

| Question | Required evidence | Distinct answers |
|---|---|---|
| Who depends on this module? | Scoped requirement or import and a justified link to a declaration | Consumer and provider occurrences, grouped by repository on request |
| What does this call request? | Invocation, receiver, client construction and contract evidence | Qualified operation |
| Who can serve it? | Compatible operation and explicit registration | Service and registration site |
| Where does the client point? | Connection, consuming workload, slot, environment and binding | Scoped service target |
| Which implementation can I open? | Same call and service on both branches, registration, qualified receiver and definition | Registration and definition site |

An import proves an import. A read of `HEALTH_ADDR` proves a read. Linking either one
to a particular call requires evidence of how that call constructs and uses its client.
A bare method name, environment key or matching repository cannot supply this link.
Include the relevant module, build, receiver, namespace and workload in each join.
A feature query enumerates evidenced call sites and answers per site. A name search
can help a reader pick a starting point.

Each derivation has a **witness** keyed by its rule, ordered premise IDs and parameters
that affect the result. A premise can refer to an earlier witness. Each key must determine
one conclusion and its exact support. Keep independent witnesses for the same value.
Follow them to the original sources, intermediate repositories and assumptions. Use
bounded steps for the first trace. Report unsupported depth explicitly.

### Answers, trust and retraction

For a fixed subject, question and scope, collect **all** supported values before ranking,
grouping or limiting the display. Distinguish no match, one observed value and alternatives.
Multiple registrations can be expected. Competing targets for one exclusive slot conflict.
A missing call site differs from a known site with an unknown operation.

Report gaps separately. One observed value with a relevant skip stays provisional.
Confirmation requires unique answers at the steps that select the result, adequate
coverage in the reviewed scope and no AI assumption in that witness. A configuration
can select one of several compatible registrations by service. A missing source file
cannot select between competing configurations. Prove the criterion in both directions.

Withdrawing an assumption removes exactly the witnesses that depend on it. A value
survives whenever another witness supports it. Recompute summaries and confidence.
No positive key can appear for the first time on withdrawal. This is why ranking
belongs in presentation. Reverse impact follows both providers and intermediate
repositories in the chosen dependency view.

### Product and verification

Keep one `mitos` executable for scans, offline queries and verification. Keep providers,
consumers, explanations, unresolved references and graph export. A provider may have
no consumers. Preserve same-repository evidence even when a view groups repositories.
Move designated test files, expected pairs and automatic benchmark reports into evaluation.
Repository revision pins remain mandatory. A test corpus must never silently restrict a trace.

Full verification independently repeats selection, extraction and admission from trusted
pins and accepted records, bypasses cached results and compares the entire canonical
snapshot. Never take fetch locations, executables or trust decisions from a report.
Keep supplied-mark validation and independent byte checks as diagnostics. A consistent
subset can pass these checks, so only full replay can verify extraction completeness
for the selected inputs and accepted models.

Retire `mitos-run graph`, v1 `graph.json`, copied chains and old plugin contracts at
cutover. Reject incompatible snapshots and caches. Regenerate records through acceptance
and rescan from pins. No converter or parallel resolver is required. The
[Phase 4 exit criteria](../plan/phase-4.md#exit-criteria) define what must still work.
