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

On revision `a1f0e8d4` with four jobs and five accepted plugins, the sample
produced 390 file and plugin combinations, 1,370 facts, 2 edges, 1,366
unresolved rows and zero skips or refusals. The hashes below cover those
reports with only the five accepted-record digests updated through the #1118
records. A fresh scan of those records, with each new digest replaced once
by the old one, reproduced the previous reports byte for byte. Timing
comparisons require matching reports from both arms on every pair.

| File | SHA-256 |
| --- | --- |
| sample.tsv | `0bee1fdff5b9a60505c217bcefb923dd85cb8d8a51b281e12a9246f346846fd3` |
| Synthetic repos.tsv | `4ce7e09c01e922d4dac10cbc6b30a74e013a423ea293161bf4f482498d4aa774` |
| graph.json | `579041aee86d52d5ef0aae666d466eb9c35dd260a33b3edd99e57b3416701e93` |
| graph.md | `ef59380d3d5fb3167d95bf27942e94e0ac42223ac2ed0a84538370ec820825ba` |
