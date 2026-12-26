# Example responses

Each file is one response of the query contract in JSON, version 1. The schema is `encode` in
`core/Mitos/Core/Query/Schema.lean`, and [the architecture](../../../docs/architecture.md#shared-query-contract)
has a table of the fields. `--json` writes the same value on one line.

`files` in `core/Mitos/Core/Query/SchemaExamples.lean` holds the same responses as Lean values, which are
proved well formed. `lake --dir run test` reads each file and compares it with them. The snapshots,
repositories and offsets are made up.

| File | Shows |
|---|---|
| `consumers` | Two repositories declare the key, so the reference conflicts |
| `consumers-absent` | A key that nothing has. It is a result and not an error |
| `consumers-gaps` | Each kind of coverage gap |
| `providers` | Declarations, used or not |
| `providers-origins` | Each role, scope and origin of an observation, and references that are only counted |
| `explain` | Why `web` depends on `sdk`, with the other declaration that also fits |
| `graph` | Declarations, a reference and the edge that repeats its witness |
| `graph-no-rule` | A reference that no rule takes |
| `graph-through` | An edge that goes through a binding in a third repository |
| `trace` | Two bindings to one target, and a second target with no source |
| `trace-two-registrations` | Two services register the operation, and production configures one. The program of a registration is not known |
| `trace-gap` | A file that was not read, so nothing after it is confirmed |
| `trace-open-item` | A registration that nothing links |
| `trace-no-environment`, `trace-unknown-environment` | No target, and the environments that the snapshot names |
| `trace-overlap` | Two calls at the position |
| `trace-no-call`, `trace-skipped-file` | No call and no file at the position, with the gap that could hide one |
| `trace-unread-call` | No call at the position that Mitos reads, in a file that imports a generated client. `clients` leads to each of its methods |
| `trace-excluded-file` | A file that the policy kept from each extractor, for each reason |
| `diagnostics` | Findings that no accepted model stands behind |
| `impact` | The files that a change can reach, a build where it reaches none, and each kind of gap and reason |
| `impact-repository` | The repositories that a change can reach |
| `impact-unknown`, `impact-in-no-build` | A build that does not hold the file, and a file that no build holds |
| `path` | Two routes, by the positions of their steps, and the import that both need |
| `path-too-many` | More routes than a list may hold, so there is none |
| `error-*` | Each error code |
