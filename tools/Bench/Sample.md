# Sample v1

The sample keeps the 193 Go inputs of #1240. To reproduce the workload, use
[sample.tsv](sample.tsv) from the trusted harness. Each LF-terminated row names
the destination, repository from [run/repos.tsv](../../run/repos.tsv), pinned
commit, source path and Git blob ID, separated by tabs. Resolve the path at that
commit and check the blob ID before copying its bytes. No source checkout or
candidate file selection is needed.

We originally took the ordered `files` rows for GoImport from the full Phase 3
graph on 13 repositories. For each zero-based index `i` from 0 through 191,
we took row `floor((2*i+1)*28856/384)`, numbering the first row 0. This samples
the middle of each equal interval. The committed list freezes that choice even
if file discovery changes later. It contains paths and hashes only. Source
licences remain those in the original repositories.

## Synthetic repositories

In `sample`, place the 192 blobs at `f000.go` through `f191.go`. Add the files
below. Strings use JSON escapes and include the final LF. All files use Git
mode 100644. The SDK repository has just one file.

| Repository | Path | Bytes |
| --- | --- | --- |
| sdk | go.mod | `"module example.com/sdk\n\ngo 1.22\n"` |
| sample | extra.go | `"package app\nimport \"example.com/sdk\"\n"` |
| sample | go.mod | `"module example.com/sample\nrequire example.com/sdk v1.0.0\n"` |
| sample | deps.toy | `"require left-pad\n"` |
| sample | .github/workflows/test.yml | `"jobs:\n  test:\n    steps:\n      - uses: actions/checkout@v4\n"` |

Use Git SHA-1, one parentless commit per repository, author and committer
`bench <bench@localhost> 1000000000 +0000` and message `v1\n`. The v1 metadata
fixes the local identities and paths used in the original experiment. Use the
header from `run/repos.tsv`, then rows in the order below with fixture label
`MIT`. This label is part of the test input and does not relicense copied files.

| Name | URL | Commit |
| --- | --- | --- |
| sdk | file:///inputs/sdk | `043000f04d0acf958727f54d4e9aaa9611912dd6` |
| sample | file:///inputs/sample | `b0b4d89cd15e40d0ae41070fdfdfe72eb0ac04e0` |

## Reference scan

On revision `a1f0e8d4` with four jobs and five plugins, the sample
produced 390 file and plugin combinations, 1,370 facts, 2 edges, 1,366
unresolved rows and zero skips or refusals. Since the rule table (#1527) no
rule asks about a toy requirement, so the one in `deps.toy` left the
unresolved rows and 1,365 remain: all facts but the two module
declarations, the two requirements that they answer, and that toy
requirement. Comparisons require these
counts, and the same snapshot and answers from both arms on every scan. Their
hashes are not kept here, because a snapshot holds each plugin's inputs
digest. `LeanImport` joined later and reads none of the inputs, neither here nor in the full
profile: the sample has no `.lean` file, and neither do the 13 pinned trees of
[run/repos.tsv](../../run/repos.tsv). `GoGrpcStub` and `ProtoRpc` joined after it and read none of
the sample's inputs either: the sample's names end in `.go`, not in `.pb.go` or `.proto`.
`GoGrpcClient` and `GoGrpcServer` read all 193 `.go` files, so the sample now has 776 combinations and
1,519 facts: 138 `go.method`, 8 `grpc.client-call`, 2 `grpc.raw-call` and one `grpc.registration-gap`
more. No rule reads these, so the edges and the unresolved rows stay the same. `DeployBinding` reads the
workflow `test.yml`, the 777th combination, and gives no fact. `GoGrpcConn` reads the 193 `.go` files
too, which makes 970 combinations, and adds 3 `go.main` and 2 `grpc.connection-gap`, so 1,524 facts.

| File | SHA-256 |
| --- | --- |
| sample.tsv | `0bee1fdff5b9a60505c217bcefb923dd85cb8d8a51b281e12a9246f346846fd3` |
| Synthetic repos.tsv | `4ce7e09c01e922d4dac10cbc6b30a74e013a423ea293161bf4f482498d4aa774` |
