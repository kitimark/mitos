# Links that VTA has and mitos does not, in real Go projects

VTA is the analysis of `golang.org/x/tools/go/callgraph/vta`. It is no truth: it mixes all values of one type. Each link that only VTA has is a question to us, and this
list says what the answer was. How to measure: `vta/main.go`, `cmp.py`. `dead` in its output is a call behind a constant that is false, such as `if debug`, which the
compiler leaves out too.

| Project | Found | Function is open | Missing | Of these behind a false constant |
|---|---|---|---|---|
| hashicorp/raft | 720 | 0 | 0 | 0 |
| etcd | 11,452 | 38 | 103 | 0 |
| Prometheus | 18,126 | 6 | 10 | 0 |
| typescript-go | 63,404 | 255 | 281 | 1 |
| grpc-go | 12,397 | 104 | 101 | 0 |
| `cmd/compile` of Go 1.27 | 60,549 | 4 | 298 | 200 |
| `go/types` of Go 1.27 | 3,567 | 6 | 48 | 48 |

`Found` counts also what goes through a library (`box`).

## Read, and right as it is

For each of these the source was read, up to where the values are made.

| Where | Links | Why |
|---|---|---|
| etcd `tests/robustness/options/cluster_options.go:47` | 27 | `scenarios.go` puts one option into this list |
| etcd `pkg/grpctesting/stub_server.go:87` | 7 | `cleanups` gets two functions |
| etcd `client/v3/leasing/kv.go:115` | 12 | `lkv.Txn` gives a `*txnLeasing`, and no other one |
| etcd `server/proxy/tcpproxy/userspace.go:187` | 1 | the listener is the one of `net.Listen`. Only `embed` makes a `limitListener` |
| Prometheus `promql/parser/prettier.go:182` | 8 | `needsSplit` is called with five types of nodes |
| typescript-go `internal/core/core.go:744` | 62 | three functions loop over what `ConcatenateSeq` gives |
| typescript-go `internal/ls/lsutil/userpreferences.go:727` | 20 | `configPathParsers` has one function |
| typescript-go, 44 without a place; Prometheus, 2 | 46 | a generic function that calls itself with another type argument: the same function in the source |
| `cmd/compile`, `Underlying` and `String` | 71 | `importer.anyType`: nobody makes a value of it |
| `cmd/compile` `types2/named.go:279`, `noder/unified.go:258`, `base/base.go:21` | 18 | each of the three lists gets its functions in one place |
| grpc-go `credentials/google/xds.go` | 36 | `NewWithMode` makes it of one TLS and one ALTS |
| grpc-go `internal/transport/transport.go` and who reads from it, `mem.emptyBuffer` | 10 | only `Slice` and `MaterializeToBuffer` give one, and the transport calls neither |

## Read, and it was a wrong "no"

- etcd `tests/framework/e2e/cluster.go:964`, 26 links: only a test calls `UpdateProcOptions`, with options of this package. Now the answer says that it is not known
  (`go/method-only-a-test-calls`).
- Prometheus `cmd/promtool/sd.go`: what reflection makes and puts into a field (`go/reflect-struct-of`, `go/reflect-field-address`).
- Prometheus `storage/merge.go`, `Less` of a heap: the receiver of a method that a library calls (`go/receiver-heap-field`).

## Not read yet

Nobody should take these for right.

- etcd: 30, such as `tests/robustness/traffic/kubernetes.go:311` to `:313` (12), `tests/framework/integration/cluster.go:1208` (6), `tests/framework/e2e/cluster.go:197` (4),
  `tools/local-tester/bridge`, `server/etcdserver/txn/delete.go:34`, `server/proxy/grpcproxy/election.go:54`.
- typescript-go: 155, such as `internal/fswatch/debounce.go:121` (27), `internal/checker/nodecopy.go:211` (25), `internal/checker/checker.go:14081` (23),
  `internal/ls/lsutil/userpreferences.go:829` and `:760` (22), `internal/core/workgroup.go:74` (9), `internal/tsoptions` (18), and the file systems in `internal/execute`.
- grpc-go: 55, such as `interop/client/client.go:144` (8), and one or two at each of about 45 places in `balancer/`, `internal/xds/` and `credentials/alts`.
- `cmd/compile`: 9, such as `ir/node.go:71`.
