# Links that VTA has and mitos does not, in real Go projects

VTA is the analysis of `golang.org/x/tools/go/callgraph/vta`. It is no truth: it mixes all values of one type. Each link that only VTA has is a question to us, and this
list says what the answer was. [The README](README.md) says how to measure. `dead` in its output is a call behind a constant that is false, such as `if debug`, which the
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
| etcd `tests/robustness/traffic/kubernetes.go:311` to `:313` | 12 | `RecordingClient.Txn` gives a `*wrappedTxn`, and each of its methods gives itself |
| etcd `tests/framework/integration/cluster.go:1208` | 6 | `ServerClosers` gets two functions, both called `closer` |
| etcd `tests/framework/e2e/cluster.go:197` | 4 | only tests give `WithTickMs` and its like to `NewConfig` |
| etcd `tools/local-tester/bridge` | 5 | its connections are those of `net.Dial` and `net.Listen` |
| etcd `server/etcdserver/txn/delete.go:34` | 1 | the server has a `*watchableStore`. Two tools make a `*store`, and give it to nobody |
| etcd `server/proxy/grpcproxy/election.go:54`, `v3electionpb/gw/v3election.pb.gw.go:425` | 2 | the client is made by `NewElectionClient`. The adapter needs the build tag `cluster_proxy` |
| grpc-go, `baseBalancer` behind `balancer.Balancer` | 14 | nobody calls `base.NewBalancerBuilder` |
| grpc-go `balancer/lazy` | 3 | both callers give it the builder of `pick_first` |
| grpc-go, `testWRR`, `faketransport`, `fakeclient`, `tlsCreds` of `experimental/credentials`, `aes128gcm` | 24 | only tests make one |
| grpc-go, `manual.Resolver` | 3 | nobody registers it: who makes one gives it to `grpc.WithResolvers` |
| grpc-go `internal/xds/clients/xdsclient/xdsclient.go:182` | 4 | the recorder is always a `MetricsRecorderList`, whose function calls the others |
| grpc-go `interop/client/client.go:144` | 7 | the field gets what `NewTLS` and `NewClientTLSFromCert` give |
| grpc-go `mem/buffers.go:250`, `:257` | 2 | as for `mem.emptyBuffer` above |
| `cmd/compile` `ir/node.go:71` and `:482`, `escape/utils.go:174` | 9 | each caller gives one known type of node |
| typescript-go `checker.go:14081`, `nodecopy.go:211`, `core/workgroup.go:74`, `fswatch/debounce.go:121` | 84 | each list gets its functions in one or a few places. VTA takes each `func()` of the program |
| typescript-go `ls/lsutil/userpreferences.go:829` and `:760` | 22 | one map has the functions that parse, another one those that write, and `configPathParsers` is a third one |
| typescript-go, a `vfs.FS` in `tsoptions`, `execute/build` and `execute/incremental` | 27 | the hosts there are those of the command line or of a session. `sourceFS`, `trackingvfs` and `wrapvfs` are in others |
| typescript-go, who iterates: `core.go:56`, `checker.go:1773`, `scanner.go:2887`, `classfields.go:3560` | 10 | the caller goes through `ConcatenateSeq`, whose function calls the next one, or is another one |
| typescript-go `core.go:211`, `ast/utilities.go:926` | 8 | each has one caller, with other functions |
| typescript-go `contentmapper/hostimpl.go` | 3 | a closer there is a connection to a mapper |
| typescript-go `tstransforms/metadata.go:267` | 1 | behind a constant that is false |

## Read, and it was a wrong "no"

- etcd `tests/framework/e2e/cluster.go:964`, 26 links: only a test calls `UpdateProcOptions`, with options of this package. Now the answer says that it is not known
  (`go/method-only-a-test-calls`).
- Prometheus `cmd/promtool/sd.go`: what reflection makes and puts into a field (`go/reflect-struct-of`, `go/reflect-field-address`).
- Prometheus `storage/merge.go`, `Less` of a heap: the receiver of a method that a library calls (`go/receiver-heap-field`).

All links of the table above are read.

# Not done for C and C++

Nothing here is a wrong "no" that we know of, apart from the second line.

- Seven cases are too wide, and each has a `note:` with the reason: `c/compared`, `c/swap-tables`, `c/two-shared`, `c/unset-hook`, `cpp/function-type-other`, `cpp/template-other`, `cpp/virtual-two-callers`.
- Lean's kernel: 4 links of a real run are not found, such as `lean::run_shell_main` to `lean_io_exit`. The other 10,480 are.
- `c/links/run.sh`: `lean_side` to `deep` is open, and the truth is no. Lean's runtime gets a value there that nobody follows.
- Go's own source: each of the 34 stored `--direct` questions is open, 16 were complete. `cmd/trace` and `internal/trace/traceviewer` count as broken, and the likely reason is a script that `//go:embed` names and that is left out there.
- A file of C that does not compile opens a question of one step about Go only for what C can name (`forC` in `Cli/Found.lean`). In a walk (`ask` without `--direct`) it still opens each question, and so it does
  in a project with Lean, where C can name each function. The other way it is not the same rule: a file of Go that is not there yet can name each function of C, so broken Go opens each question about C.
- `forC` does not see a symbol of Go in a header that is missing, if the file itself has no assembly and no `dlsym`.
- Go's own source: the walks (questions without `--direct`) were not asked with the limit.
- `_cgo_export.h`, which cgo makes, is not there for a file of C beside Go, so that file does not compile for the reader.
- The long walks in redis, sqlite, argo-cd and TypeScript: nobody checked their less sure names by hand.
