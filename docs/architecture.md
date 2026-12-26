# Mitos architecture

This is the design behind [Phase 4](../plan/phase-4.md). The [runner guide](../run/README.md)
describes the commands and the snapshot that work today. The uses of Lean declarations and
proofs have no code yet ([#1392](https://github.com/kitimark/mitos/issues/1392)).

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

`mitos scan` writes one file, `snapshot.jsonl`, with the evidence of a scan and none of its
answers (#1313). Its types, checks and format are in `core/Mitos/Core/Snapshot/`. `Mitos.Impl.Snapshot` reads
and writes it, and `mitos-gate core` judges both. `MitosRun.Answer` derives the answer of each query from it.

| Record | Contents |
|---|---|
| Manifest | Format and rule versions, the counts of the records below, each repository with its commit, its number of paths that are not UTF-8 and what a person read about its modules, and each extractor with the digest of its inputs and the types that its model declares |
| Build context | The Lake context that Lean imports resolve in, its toolchain, and each Lake file that it was derived from, by blob |
| File | One path as one extractor saw it: repository, path, role, blob, and how it ended. It was read, or its worker failed, or its marks were refused, or it was skipped or excluded, with the reason |
| Observation | Inside the record of its file: occurrence ID, type, and named UTF-8 byte offsets, lengths and text for offline use |

An observation's scope, site, key, origin and commit are not stored. They follow from its type, its
file and the manifest (`Mitos.Snapshot.scan`), so no copy can disagree with them.

Assign IDs in deterministic admission order, from zero and with no holes. Filtering and retraction
preserve those IDs. A fresh scan can assign new ones. Keep indexes, witnesses, unresolved lists,
status, repository pairs and rendered reports derived. The snapshot alone supplies offline queries.
A query on a supplied snapshot must disclose that its contents have not been independently
verified unless the reader has actually established that fact.

A reader checks the form of the file, and refuses it whole when the form is wrong
(`Mitos.Snapshot.Ok`). It cannot see that a text is not in the pinned file, that an occurrence is
missing, or that a role, a release, a blob or a digest is wrong. `mitos verify` finds a wrong text, role,
release, blob or digest by building the snapshot again from the pins, and only its `--rescan` finds a missing occurrence.

#### Snapshot fields, version 6

Versions 1 to 4 were those of `graph.json`, and version 5 had no `releases`, no `outside` and no `role` of
a skipped file. The schema is `lines` in
`core/Mitos/Core/Snapshot/Schema.lean`, and `Snapshot/Examples.lean` shows a whole file. The file is
lines of JSON: the manifest, then the build contexts, then the files. An object holds these fields in
this order.

| Object | Fields |
|---|---|
| manifest | `version`, `rules`, `builds`, `files`, `entries`, `repos`, `extractors` |
| repository | `name`, `url`, `commit`, `licence`, `unnamed`, `releases` (`path`, `version`), `outside` (`path`, `target`, `repo`, `mod`) |
| extractor | `name`, `inputs`, `types` |
| type | `name`, `scope`, `site`, `unsupported`, `shapes` |
| shape | `fields`, `key`? (`kind`, `parts`) |
| part of a key | `kind`, then `text` (`text`) or `name` (`field`) |
| build context | `kind` (`build`), `name`, `toolchain`, `inputs` (`repo`, `path`, `blob`), `complete`, `packages`, `files` (`repo`, `path`) |
| package | `name`, `mapping`, `targets`, `requires` |
| target | `package`, `name`, `dir` (`repo`, `path`), `shape` |
| shape of a target | `kind`, then `roots`, `globs` (`lib`), or `root` (`exe`) |
| glob | `kind`, `module` |
| file | `kind` (`file`), `extractor`?, `repo`, `path`, then the fields of its `end` |
| `end` of a file | `role`, `blob`, `end`, then `found` (`read`), `status` (`failed`) or `why` (`refused`). Or only `role`?, `end`, `why` (`skipped`), or `end`, `why` (`excluded`) |
| `why` of refused marks | `kind`, then `count` (`too_many`), `type`, `fields` (`undeclared`), nothing (`repeated`, `out_of_order`), or `mark` (`unread`), the position of the mark |
| observation, in `found` | `id`, `type`, `fields` |
| field of an observation | `name`, `start`, `len`, `text` |

- A field with `?` is left out when it has no value. Only a path that no model could be asked about has
  no `extractor`, and it is the only skipped one with no `role`. Nothing is ever `null`.
- `releases` and `outside` hold what `run/releases-reviewed.tsv` says of the commit. A folder of a repository
  that the scan does not hold once is left out. The `go.mod` at `path` is the release `version`, and the
  folder `target` that it names outside its repository is the one of the `go.mod` at `mod` in the
  repository `repo`.
- `builds`, `files` and `entries` in the manifest are counts, so a file that was cut is refused.
- In the `files` of a build context and the `dir` of a target, a `path` is a list of names. Anywhere
  else it is one string.
- A `scope` is `runtime`, `dev`, `test` or `build`. A `role` is `source`, `test`, `example`,
  `generated`, `vendored` or `fixture`. A `mapping` is `toml`, `code` or `unexamined`. The `kind` of a
  glob is `one`, `submodules` or `and_submodules`.
- The `why` of a skipped file is `unaskable`, `link`, `submodule`, `not_utf8` or `too_large`, and of an
  excluded one `vendored`, `testdata` or `ignored`.
- A scan lists the paths that no extractor was asked about, then the files by extractor, repository
  and path.
- Numbers are integers up to 2^53 − 1. Offsets and lengths count UTF-8 bytes.
- **There is one spelling.** A reader takes only the bytes that Mitos writes for the value.
- **A version is closed.** Any change to a field, a code, an order or a meaning raises `version`, and
  any change to a rule raises `rules`. A reader refuses another version of either, since an old scan may
  not have collected what a new rule needs.

### Typed relations in Lean

[One rule table](../core/Mitos/Core/Spec/Rules.lean) replaced the fixed direct and bound chains
(#1311). Its rules are small positive relations over observations, each a pure function with a
specification. It adds a result when its own premises hold. Avoid rules that choose a
winner because some other candidate is absent.
[The rules of a gRPC trace](../core/Mitos/Core/Spec/Rules/Grpc.lean) answer four of the questions
below, from the call to the operation, its contract, the registrations and the handler's methods.
[Those of a target](../core/Mitos/Core/Spec/Rules/Binding.lean) follow the call to the service that the
deployment files of one environment name for the variable that its connection reads.
[Those of a source](../core/Mitos/Core/Spec/Rules/Source.lean) join both branches: the program that this
service runs, its registration of the operation, and the method of the handler. A query for a trace gets
these rules, and one about dependencies gets `Rules.Go.table` (`MitosRun.Answer.rules`).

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

## Lean source analysis

The [Lean pilot](../plan/phase-4.md#lean-source-pilot) asks three different questions.
Which modules can reach this one by imports? Which declarations refer to this
constant? Which proofs or builds should a maintainer inspect? A route through
imports can explain how a name became available. It cannot establish which
declaration used it, whether an import is necessary or whether a build will fail.

### Subjects and evidence

A module belongs to a pinned repository and Lake package in a specific build
context. Record the toolchain, dependency revisions, target, source roots and
module name. A declaration adds its originating module, environment and qualified
name. Keep the challenge and solution environments separate even when both declare
`Mitos.Impl.Rules.resolve`. Preserve the source path, blob and file role on each occurrence.

| Relation | Support and limits |
|---|---|
| Explicit import | Keep the original name span, order and public, meta and all modifiers. Distinguish implicit imports. Resolve the name separately against the visible module inventory. |
| Module provider | Derive the name from the pinned path and reviewed Lake mapping. Retain the mapping and path as premises. A file can omit its own module name. Never invent a provider span. |
| Module impact | Follow positive-length import steps in reverse within scope. Keep the original import witnesses. Derive repository summaries separately so two modules in Mitos stay distinguishable. |
| Declaration reference | Tie each spelling and byte range to a declaration in its environment. Qualifiers and aliases can make the spelling differ from the declaration name. |
| Type, body or proof dependency | Identify the referencing declaration and the part of its elaborated term that uses the constant. Preserve the distinction between a source occurrence and a generated helper. |
| Implementation and optimization | Link a specification to its implementation through the reviewed obligation. Distinguish an equality theorem, its compiler registration and an observed execution. |

For example, [Tables](../run/MitosRun/Tables.lean) can reach a Batteries module
through several Mathlib import paths. Withdrawing one path removes its witness.
Keep a value while another support survives. If the inventory is incomplete,
report the gap even when one provider remains. Evaluate each path under the
actual import flags before claiming visibility. A bounded path listing must
disclose its bound separately from the reachability result.

### Trust boundary

Follow the [admission contract](#extraction-and-admission) for source occurrences
and prove provider derivation separately. Before a relation can support a verified
answer, specify its supported forms, prove occurrence coverage and the applicable
[resolver properties](../plan/phase-4.md#formal-guarantees), and replay from
independently trusted pins. Reading an import header with Lean is useful for
comparison. It does not by itself satisfy the extractor obligations.

Keep unaccepted findings in a separately labelled diagnostic part of the typed
result. If retained for offline use, bind them to the snapshot, build inputs,
toolchain and artifact digests. A matching digest establishes identity only.
Ignore mismatched data and report affected coverage. Never load a project's code
or execute its build to answer an offline query. Collect compiler data only in a
separate, controlled build of trusted inputs.

Diagnostics cannot become premises for admitted relations, change verified
status or close an evidence gap. Removing them leaves every admitted answer,
witness and assumption unchanged. Keep diagnostics about generated code, tests
and missing metadata visible to readers even when a verified answer exists.
A search that omits a module cannot establish absence there.

## Library boundaries

Start with the [pinned libraries](../core/lake-manifest.json) and the
[existing proofs](../reports/phase-4-libraries.md). Prefer a library definition
when it expresses the reviewed relation. When it forgets information, use it
only for the view that can safely forget it. For example, two bindings to North
give one distinct target but still require two witnesses.

| Boundary | Reuse | Preserve in Mitos |
|---|---|---|
| Extraction | GoLex, line and UTF-8 span lemmas, existing plugin witnesses | Prove occurrence coverage and grouping. A read alone cannot establish which client consumes a key. Keep L4YAML behind the gate. |
| Resolution | Lean lists, Batteries and Mathlib product, filter and uniqueness lemmas | Join scoped occurrences. Deduplicate values and assumptions only after preserving ordered supports. Prove exact retraction, including alternate supports. |
| Indexing | Std `List.groupByKey` and `HashMap` for equality joins | Prove bucket lookup equals the ordered reference filter. Build the index once. Keep canonical output independent of hash iteration. |
| Impact | Mathlib `Relation.TransGen` over the existing dependency step | Preserve positive-length reachability through intermediate repositories. A zero-step CSLib path can help with future wrappers but would change impact for an isolated root. |
| Interfaces | Pinned Cli for syntax and help where its behavior fits, existing query and replay proofs | Keep subject and scope validation, error classification, verification and all answer decisions in Mitos. |

Reuse the [check matrix](process.md#what-runs-where) for every affected component.
The same statement, axiom and acceptance requirements apply when a proof uses
a library. A measured optimization must also preserve the reference semantics.

## Shared query contract

A maintainer at a terminal and a script reading JSON ask the same
question of the same snapshot. The Lean core computes one typed result. Only
the rendering changes. A local query needs no running service or Git checkout. The
types, the check that a result is well formed and the JSON schema are in
`core/Mitos/Core/Query/`.

```text
snapshot + typed request → Lean query → typed result ┬→ CLI text
                                                    └→ CLI --json
```

### Request and result

A request selects a snapshot, query, subject and scope. A trace locates a site by
repository, path and zero-based UTF-8 byte offset at the snapshot's revision.
Pass the environment explicitly to ask about routing. Without it, show candidates
and explain why no environment was selected. Never silently choose production.
If the position overlaps several sites, return the choices with their spans.

| Part of a successful result | What every reader can recover |
|---|---|
| Context | Contract version, snapshot identity, verification state, query, subject and effective scope |
| Questions | Each question's distinct answers, status, unresolved reasons and coverage gaps, even when some answers exist |
| Support | Every alternative witness for each answer, its rule, ordered premises and exact assumptions |
| Evidence | Referenced observations with repository, revision, path, named byte spans, text and origin |

For a trace, return separate questions for operation, registrations, configured
targets and source. Keep source candidates distinct from selected paths. In the
North and West example, both outputs must report the target conflict alongside
the one path to North. A renderer may group witnesses under an answer. It cannot
choose a winner, recompute status or drop an alternative. Reference IDs resolve
within the result and identify their originating snapshot.

The [Lean pilot](#lean-source-analysis) adds files and repositories as subjects of
this contract, for import paths and reverse impact. Declaration uses are to get the
same typed answers (#1392). Include the relation, supporting locations, coverage
and trust of each finding. Preserve that distinction in text, JSON and later MCP.
A successful query may have only diagnostic findings. These findings are
structured result data. Operational messages still go to stderr.

### CLI and JSON

`providers`, `consumers`, `explain`, `graph`, `trace`, `impact` and `path` take `--json`. For
example, these two requests differ only in presentation.

```sh
mitos trace --snapshot snapshot.jsonl --repo checkout --path client.go --byte 42 --env production
mitos trace --snapshot snapshot.jsonl --repo checkout --path client.go --byte 42 --env production --json
```

| Operation | Subject |
|---|---|
| `trace` | Pinned source position and optional environment |
| `providers` | Declarations in scope, including those with no consumers |
| `consumers` | Exact provider key |
| `explain` | Directed consumer and provider pair |
| `graph` | Dependency view with support for each edge |
| `impact` | Lean file or repository that changes, and optional build context |
| `path` | Two Lean files, with an optional number of steps and build context |

In JSON mode write one versioned document to stdout and send operational messages to stderr.
Keep ordering deterministic. Preserve exact source strings and byte offsets.
The top level carries a query contract `version` and exactly one of `result` or
`error`. An empty, ambiguous or incomplete answer is a successful `result` with exit
status zero. Invalid input, unsupported versions, unreadable snapshots and scans that
did not look for everything the rules read fail with nonzero status. Scripts can branch on a stable error code. For example, a
query against an old graph would return the following response.

```json
{
  "version": 1,
  "error": {
    "code": "unsupported_snapshot_version",
    "message": "Rebuild the snapshot from the pinned repositories."
  }
}
```

#### Response fields, version 1

The schema is `encode` in `core/Mitos/Core/Query/Schema.lean`, and
[`run/RunTest/Query/`](../run/RunTest/Query/README.md) has examples. No answer has the value
`file` yet, so none shows it. An object holds these fields in this order.

| Object | Fields |
|---|---|
| response | `version`, then `result` or `error` |
| error | `code`, `message` |
| result | `request`, `verification`, `answer`, `coverage`, `evidence`, `diagnostics` |
| request | `snapshot`, `query`, `scopes` |
| query | `kind`, then `repo`, `path`, `byte`, `env`? (`trace`), `ident_kind`?, `key` (`consumers`), `consumer`, `provider` (`explain`), `subject`, `context`? (`impact`), or `start`, `finish`, `steps`?, `context`? (`path`) |
| subject of `impact` | `kind`, then `file` (`file`) or `repo` (`repository`) |
| answer | `kind`, then `trace`, `contexts`, `answers` (`imports`), or `providers`, `findings`, `unlisted`, and `edges` for a graph |
| trace | `kind`, then `gaps`, `excluded` (`no_file`, `no_site`), `clients` (`no_site`), `sites` (`choose`), or `id`, `findings` (`site`) |
| finding | `question`, `subject`, `env`?, `outcome`, `answers`, `reasons`, `gaps` |
| answer of a finding | `value`, `witnesses` |
| value | `kind`, then `id` (`occurrence`), `name` (`operation`, `definition`), `id`, `program`? (`registration`), `env`, `service` (`destination`), `program`, `definition` (`source`), or `repo`, `path` (`file`) |
| witness | `key`, `assumes`, `status` |
| key | `rule`, `param`, `support` |
| reason | `kind`, then nothing (`no_rule`), `known` (`no_environment`, `unknown_environment`), `rule`, `param`, `support`, `wants` (`stopped`), `support`, `wants` (`unlinked`), or `question`, `outcome` (`rests_on`) |
| excluded extractor | `extractor`, `why` |
| known environment | `name`, `support` |
| edge | `consumer`, `provider`, `ident`, `scope`, `through`, `key` |
| coverage | `read`, `excluded`, `gaps` |
| coverage gap | `kind`, then `repo`, `path`, `extractor`?, `role`?, `why` (`file`), `id` (`form`), `question`, `env`?, `why` (`question`), or `count` (`unnamed`) |
| evidence | `id`, `repo`, `rev`, `path`, `role`, `scope`, `origin`, `type`, `unsupported`, `ident`?, `site`, `fields` |
| origin, or an entry of `assumes` | `kind`, then `name` (`extractor`) or `id` (`human_declared`, `ai`) |
| ident | `kind`, `key` |
| field of an observation | `name`, `start`, `len`, `text` |
| `site`, `span` | `start`, `len` |
| diagnostic | `origin` (`tool`, `toolchain`, `inputs`), `relation`, `context`, `subject`, `start`?, `found`, `bound`? (`steps`, `more`), `answers`, `reasons`, `gaps`, `places` |
| answer of a diagnostic | `name`, `place`?, `steps`?, `sure`, `supports` (`places`, `notes`) |
| reason, gap or note of a diagnostic | `code`, `about` |
| place | `repo`, `path`?, `span`?, `text`? |

The answers of `impact` and `path` have [objects of their own](#answers-about-lean-imports).

- A field with `?` is left out when it has no value. Nothing is ever `null`.
- **An occurrence id is no position.** Look it up by the `id` of an entry of `evidence`. A finding's
  `subject`, each `providers`, `sites` and `support`, and the `id` of a trace, a value and a `form`
  gap hold occurrence ids.
- **`clients` is a warning and no answer.** It is empty unless the file of a `no_site` imports a generated gRPC client.
  Each entry is a list of occurrence ids: the import, a line of a `go.mod`, the module and a method of the client. A call of that
  method can stand at the position in a form that no extractor reads. Compare the name there with the field `method`.
  An empty list does not say that no call is there, since the scan may not hold the generated code, or the import may not lead to it.
- A finding's `gaps` and a trace's `gaps` are positions in `coverage.gaps`. A diagnostic's `place`, `places`, `subject` and `start` are
  positions in its own `places`, all counted from zero.
- Numbers are integers up to 2^53 − 1. Offsets and lengths count UTF-8 bytes.
- **A version is closed.** Any change to a field, a code, an order or a meaning raises it. Version 1
  can still change until the Phase 4 release. The text of an error's `message` can change at any time.

#### Answers about Lean imports

`impact` and `path` answer with the kind `imports`. `contexts` names each build context of the snapshot, and
`answers` has one entry for the context that was asked for, or for each that builds what the query names.
None at all says that no context builds it.

| Object | Fields |
|---|---|
| answer of a context | `context`, `found`, `steps`, `gaps`, `likely` |
| found | `kind`, then `what` (`unknown`), `files` (`files`), `repositories` (`repositories`), or `bound`, `listed`?, `sole` (`routes`) |
| affected file or repository | `file` or `repo`, `distance`, `supports`, `status` |
| listed routes | `routes`, `longer` |
| step | `import`, `file`, `witnesses` |
| gap of a context | `kind`, then `why` (`context`), `file` (`unread`, `outside`), `import`, `why` (`unresolved`), or `repo` (`unlisted`) |
| reason of an import | `kind`, then `file` (`not_pinned`, `no_file`), `package`, `target` (`executable_root`), or nothing (`no_target`, `toolchain`, `unsupported_part`, `no_context`) |
| `file`, `start`, `finish` | `repo`, `path` |

- A step is one import and one file that can provide it. Its `import` is the occurrence id of the import, and
  the evidence has the file that holds it, its bytes and its text. There is a witness for each library that
  maps the module to the file.
- `supports`, `sole` and `likely` hold occurrence ids of imports. The `steps` of an impact are those that a support
  names, and those of a path are every step between the two files, whatever the bound.
- A route is a list of positions in `steps`, counted from zero. Without `listed` there are more than 1,000 routes
  within the `bound`.
- `gaps` and `likely` are those of the context. The gaps in `coverage` are those of the whole scan.

`scan` produces the snapshot and `verify` checks it. A query response describes
one selection and has its own schema version. It cannot substitute for the snapshot
in replay. Neither a request nor a saved flag can confer verified status.

### Mitos-owned JSON codec

Mitos owns the versioned response schema, the implementation that writes it and
the Lean statements that specify it. Implement only the JSON forms needed by
the query contract. Keep library-specific types out of the public result.
Use the existing pins for string, UTF-8, number, collection and proof support.
Snapshots use the same codec of JSON texts and have a schema of their own. Leave snapshot admission,
worker messages and model acceptance separate.

```text
typed response → schema encoder → JSON value → UTF-8 writer → stdout
typed response ← schema decoder ← JSON value ← byte reader
```

Specify the supported grammar and a deterministic encoding for each version.
Keep witness references flat so trace length need not increase JSON nesting.
Define the field order accepted by the reader and how consumers represent exact
IDs and large offsets. Keep any decoder used only to check the writer out of the
public command surface. The decoder need not be a general-purpose JSON parser.

Prove that each typed response survives the schema encoding and decoding, then
compose that proof with the round trip for the **actual byte printer and parser**.
Prove the encoder meets any depth or numeric bounds. Separately check that the
reader rejects unsupported versions, mixed variants, duplicate decoded field
names and invalid references. Two spellings of the same key must be detected
before conversion to a map. An encoder round trip alone cannot establish this.
Prove the writer produces valid JSON in the specified subset. A reader and
writer that share a mistake can agree with each other.

[`Mitos.Query.Obligation`](../core/Mitos/Core/Query/Obligation.lean) states what
the decoder, the printer and the parser owe. Twelve levels hold every response
(`Response.fits_iff`), so the printer refuses one only for a number above 2^53 − 1.
`Mitos.Impl.Query` meets them, and `mitos-gate core` judges it.

[`Mitos.Respond.Obligation`](../core/Mitos/Core/Respond/Obligation.lean) states what
the function from a snapshot and a request to a response owes: the answers, supports,
gaps and reasons that `Mitos.Rules` derives, and no other. It works for any rule table
that meets `Respond.View.Ok`. A trace and the dependencies have a view each. It takes no query about Lean imports.
`Mitos.Impl.Respond.respond` meets them, and `mitos-gate core` judges it.

`run/MitosRun/Answer.lean` joins the reader of snapshots, that function and the printer for each query command
(#1366). Its theorems say that an answer is that of the snapshot in the file and that the
document reads back as the response. `run/MitosRun/AnswerText.lean` words the same response, and
`support_shown` says that the text has every support of an answer about dependencies. `trace_shown` says it of a
trace, with each observation of each support.

[`Mitos.Modules.Obligation`](../core/Mitos/Core/Spec/Modules/Obligation.lean) states what the
programs behind `mitos impact` and `mitos path` owe: the steps between Lean files, what a file or a
repository affects, the routes between two files, and what an answer could not see.
`Mitos.Impl.Modules` meets them, and `mitos-gate core` judges it. `MitosRun.Impact` calls it for both
commands, and `MitosRun.Impact.replies_right` says that each reply is the answer of the spec. CI
compares the replies with the hand labels of [`leanimpact/`](../eval/oracle/leanimpact/README.md).
`MitosRun.Impact.respond` puts the replies in the form of a query response, and `respond_right` says that the
result is well formed and holds them. The text is glue that reads this result alone.

A scan has to look for every type that the rules of a query read. If no extractor of a snapshot
declares one, the query fails with `incomplete_scan`. A trace has a table of its own, so a scan that lacks one
of its types still answers about dependencies. `mitos scan` runs every plugin of the
workspace, so a rule ships after or together with the plugins that it needs. The check does
not show that an extractor ran on every file.

An environment is what an observation has in its field `environment`. An unsupported form
can name one too. A file that the policy left out is no gap. A trace into one names the
extractors that were kept from it, and why.

Keep the [release criteria](../plan/phase-4.md#mitos-owned-json-codec) tied to
the exact Mitos functions the CLI uses. Do not fall back to a different writer
if the proofs are incomplete.

### Next interface

After Phase 4, a Model Context Protocol (MCP) adapter maps tool arguments to the
same requests and exposes structured results. Test it against the same CLI and JSON
cases, including conflicts, incomplete coverage and errors. Keep the adapter free
of resolution and trust decisions. See the [interface roadmap](../plan/goal.md#application-interfaces).

## Product and verification

Keep one `mitos` executable for scans, offline queries and verification. Keep providers,
consumers, explanations, unresolved references and graph export. A provider may have
no consumers. Preserve same-repository evidence even when a view groups repositories.
Designated test files, expected pairs and JSON and Markdown reports belong to evaluation
(`eval/score/ScanReport.lean`). Repository revision pins remain mandatory. A test corpus must never
silently restrict a trace.

Full verification independently repeats selection, extraction and admission from trusted
pins and the plugin workspace, bypasses cached results and compares the entire canonical
snapshot. Never take fetch locations, executables or trust decisions from the saved file.
Keep supplied-mark validation and independent byte checks as diagnostics. A consistent
subset can pass these checks, so only full replay can verify extraction completeness
for the selected inputs and accepted models.

`graph.json`, its copied chains, the old plugin contracts and the `mitos-run` program are gone.
Reject incompatible snapshots and caches. Accept every plugin again
and rescan from pins. No converter or parallel resolver is required. The
[Phase 4 exit criteria](../plan/phase-4.md#exit-criteria) define what must still work.
