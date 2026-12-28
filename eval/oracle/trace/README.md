# eval/oracle/trace: the first Go gRPC trace, labelled by hand

These are the expected answers for the trace of [Phase 4](../../../plan/phase-4.md#tracing), written
before any trace extractor or model exists. The model reviewers and the reports compare a result
with them. They come from reading the source and use no CodeGraph code, index, hint or fixture.

```sh
cd eval/oracle && trace/fetch-pins.sh && go test ./trace
```

`lake --dir eval/score exe trace-labels` asks the rules of #1364 and #1365 every question of the cases, on
what the plugins read, and compares the answers. `eval/score/TraceLabels/Main.lean` lists the rows that
differ, with the cause.

The fetch needs the network once, and `go test` needs none. `eval/oracle/test.sh` runs both, with the
planted mutants. The Mitos-owned example needs no fetch: `go test ./trace -skip 'Kubernetes|/kubernetes'`.

**Authorship.** Whoever writes a trace plugin does not edit this folder, and nothing under
`Plugins/`, `Models/` or `core/` may import or copy its Go code. A plugin that disagrees with a
label opens an issue. A label changes only with the source line that shows it was wrong.

## The two fixtures

- `testdata/status`: a small client, server, contract and deploy repository that Mitos owns.
  `repos/` is the base. `layers/<case>/` adds files for one case and never replaces a base file.
- `testdata/kubernetes`: the real kubelet gRPC probe. `pins.tsv` gives the commit and Git blob of
  each file, and no upstream file is committed here. `fetch-pins.sh` puts them in `repos/`, which Git
  ignores.

## The files

Every table is tab-separated, starts with a `#` header, and uses `-` for an empty field.

| File | One row is |
|---|---|
| `observations.tsv` | One named field of one occurrence: its file, role, zero-based UTF-8 byte offset, length and text. Rows with the same `id` are one occurrence. |
| `cases.tsv` | One change to the base: call sites and environments asked, layers added, files removed or skipped, observations withdrawn. |
| `answers.tsv` | One witness. A value with two supports has two rows. `support` is a set, and its order has no meaning. |
| `outcomes.tsv` | One question about one site, answered or not. `environment` is `-` for a question that no environment changes, and for a trace that selects none. |
| `gaps.tsv` | One input that the case could not read, and the questions it leaves partial. No gap means full coverage. |
| `refused.tsv` | One field of a claim that must be refused, with the reason. |

The five questions are `operation`, `registrations` (every compatible one), `definitions` (their
handlers), `destination` (the configured services) and `source` (the handlers that the destination
selects). An outcome is `unresolved`, `one`, `alternatives` (several registrations, which is normal)
or `conflict` (several destinations or sources). It counts distinct values, not supports.

**`unique` is the column for false unique answers.** It is `yes` only for one value with no gap and
no reason against it. In `conflicting-target` the source has one value and `unique` is `no`, because
West also competes and has no source.

A file's role is `test` for `_test.go` or a path under `test/`, `generated` for a Go "Code generated"
header, and `production` otherwise. Only `production` registrations and handlers answer a question.
The generated stub supplies the wire name of an operation and nothing else.

A gap on any question also reaches `source`, which joins all of them. This is the cautious reading.
A skipped file of South leaves the selected North source provisional.

## The trace matrix

| Row of the plan | Case |
|---|---|
| The same RPC twice in one function, with one key | `base`: `call-orders` and `call-payments` |
| Two connections in one function with different keys | `two-connections` |
| Generated stub, test double, method of the same name | `base`: `stub-*`, `fake-*` and `basket-*` are labelled and support no answer |
| Two services with one handler, and a switch of environment | `base`: production selects North, staging selects South |
| An unknown environment, or none selected | `base`: `development` and `-` |
| The same key in another workload | `base`: `bind-billing` supports no answer |
| Remove the binding | `no-binding` |
| Lose the operation, keep the target | `unknown-operation` |
| A second target with no source | `conflicting-target` |
| Remove the selected registration | `no-selected-registration` |
| Duplicate support, then withdraw one or both | `duplicate-binding`, `one-support-withdrawn`, `all-support-withdrawn` |
| A skipped file, or unsupported syntax | `skipped-registration`, `skipped-binding`, `unsupported-binding` |
| Fields of different calls, or a target with no span | `refused.tsv` |

The YAML in `deploy/` is the smallest form that anchors environment, workload, key and service. Its
`program` line ties a workload to a Go main package, which both the client and the selected server
need. It is not a Kubernetes format, and it does not decide the form that the binding model reviews.

## The Kubernetes probe

The call is `client.Check` in `pkg/probe/grpc/grpc.go`.

| Input | Pin |
|---|---|
| kubernetes | `c50e5395f1ae2d4a2c05f28fdcc38c0916cc1a32`, the commit in `run/repos.tsv` |
| gRPC client that its `go.mod` requires | `google.golang.org/grpc v1.82.1`, commit `ebd8f06a09426fbece97157c95c3917abff28f4e` |
| grpc in `run/repos.tsv` | v1.85.0, which is not the client that Kubernetes builds |

- **Operation.** With the v1.82.1 source the operation is `/grpc.health.v1.Health/Check`. It stays
  provisional, because `health.proto` is in neither repository. In case `run-pins`, which has only
  the pins of `run/repos.tsv`, it is unresolved. `health_grpc.pb.go` happens to be the same blob in
  both releases, but v1.85.0 is still not the version that `go.mod` names.
- **Destination.** Open. The kubelet dials `status.PodIP` and the port of the probe spec, and no
  pinned file ties them to a service.
- **Registrations.** None in production. The five in `grpc_test.go` are mocks. The one in `agnhost`
  is an image that Kubernetes builds for its tests. The Go file policy
  (`Models/GoFiles.lean`) gives `test/` the test role, so that one is no candidate either.
- **Not fetched.** `vendor/` is outside the production view. It holds the v1.82.1 stub, with the
  same blob, and etcd's server, which also registers the health service.

`probe-repos.tsv` pins the two whole repositories for `mitos scan`. The
[report](../../../reports/phase-4-trace-probe.md) compares a trace of that scan with these labels.

`fetch-pins.sh` makes a shallow fetch of each pinned commit and downloads only the files that
`pins.tsv` lists. Given several fixtures, it fetches each commit once for all of them, and the
missing files of a commit in one round trip, so its cost grows with the pinned commits and not with
the files. It fails, and writes nothing for that file, when the commit cannot be fetched after
three attempts, when the path is missing, or when the commit holds another blob. The test hashes the
bytes against the blob again. With a file missing the Kubernetes tests fail and name the script.
They never skip.

## What the test checks

1. Each field's bytes are the text at its span, and each file has the role the label says.
2. `go/parser` and a match of the whole YAML file read the occurrences again. The labels must be
   exactly those, so a new call site with no label fails.
3. Every answer, support, outcome and reason is derived again from the observations alone.
4. Each claim in `refused.tsv` is refused for its own reason.

The labels and this check have one author, so the check finds slips and not a shared misreading.
That needs the independent review of the models. `status_grpc.pb.go` is not read again by step 2.

## Building the example

This needs the network, so CI does not run it. The Go is real: it builds with Go 1.24.7 and
grpc v1.79.3, and its test calls the fake server over gRPC.

```sh
cd eval/oracle/trace/testdata/status/repos/checkout && go test ./...
```

`contracts/gen` was written by protoc 35.1 with protoc-gen-go v1.36.10 and protoc-gen-go-grpc v1.5.1.
