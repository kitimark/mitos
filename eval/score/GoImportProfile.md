# Where GoImport spends one worker launch

Run this local diagnostic from a trusted checkout on Linux with the normal gate
prerequisites. It has no role in acceptance, scanning, scoring or cache selection.
It runs **two isolated processes per file** in order, first the accepted GoImport
worker, then a native probe. Both use the gate's worker policy, input and output
caps, and default per-file timeout. The driver has the gate check the plugin,
uses the ordinary worker cache only for the accepted executable, requires
GoImport to select every path, checks the returned marks and their spans,
and requires identical ordered stdout bytes from the probe. Discard the entire run on any error.

## Reproduce the pinned sample

Start with the local Git clones for [run/repos.tsv](../../run/repos.tsv) in
`$clones/<name>.git`. This Bash example reads only the Go inputs in
[Sample v1](../../tools/Bench/Sample.md). It needs no synthetic commits.

```bash
set -euo pipefail
: "${clones:?set clones to the directory of pinned repositories}"
work=$(mktemp -d)
mkdir "$work/sample" "$work/cache"
while IFS=$'\t' read -r dest repo commit path oid; do
  git -C "$clones/$repo.git" cat-file blob "$commit:$path" > "$work/sample/$dest"
  test "$(git hash-object --no-filters "$work/sample/$dest")" = "$oid"
done < tools/Bench/sample.tsv
printf 'package app\nimport "example.com/sdk"\n' > "$work/sample/extra.go"
files=("$work"/sample/extra.go "$work"/sample/f{000..191}.go)
lake build
lake --dir eval/score build goimport-probe
lake env lean --run eval/score/GoImportProfile.lean "$work/cache" "${files[@]}" > "$work/profile.tsv"
test "$(wc -l < "$work/profile.tsv")" -eq 194
awk 'NR==1 {for(i=5;i<=NF;i++) label[i]=$i; next}
     {for(i=5;i<=NF;i++) total[i]+=$i}
     END {for(i=5;i<=NF;i++) printf "%s %.0f\n",label[i],total[i]}' "$work/profile.tsv"
```

A zero-based index identifies each argv input. The command sums nanoseconds
over 193 rows for one sequential pass. The normal worker's `worker_ns` and the
probe's `probe_ns` each surround one `Worker.launch`, excluding disk reads,
record checks, building, cache lookup and parent-side parsing and validation.
Only the probe gives the following breakdown. The same Linux monotonic clock
is read in parent and child. The seven intervals sum to `probe_ns` per row.

| Interval | Includes |
| --- | --- |
| `startup_ns` | Policy checks in launch, process and sandbox setup, runtime initialization up to entry in main |
| `stdin_ns` | Child reading stdin through EOF, including any wait for input |
| `decode_ns` | UTF-8 decoding |
| `tokens_ns` | String to characters, GoLex tokenization and conversion to an array |
| `extract_ns` | GoImport scan and conversion of entries to observations |
| `stdout_ns` | Formatting GoImport's fixed mark shape, printing and flushing stdout |
| `exit_ns` | Reporting clocks on stderr, teardown and parent completion of launch |

Pipe writes and reads can overlap startup and exit. The stdin and stdout
intervals measure the child's visible work. They omit concurrent transfer costs. Probe
printing specializes the fixed GoImport fields and adds a flush. Instrumentation,
binary layout, scheduler noise and an always-second probe can change costs.
Use the normal worker totals for context. These sequential launch measurements
do not predict an end-to-end four-job speedup.

## Failure case

With the same build and cache, pass a malformed UTF-8 file. The normal worker
exits 3. The driver must fail with `file 0: worker exit 3` before emitting a
measurement for that file.

```bash
printf '\xff\n' > "$work/bad.go"
lake env lean --run eval/score/GoImportProfile.lean "$work/cache" "$work/bad.go"
```
