# Trial: the Go reader in two steps, and a binary table for facts

An experiment that never merges (`docs/process.md`, Experiments). Today any edit reads the whole project again. Here step 1
reads one package and keeps raw facts, and step 2 joins the facts of all packages. The join knows no type of Go: a type is a
text, and two are the same if the texts are. So the join could be proved in Lean.

| Folder | What |
|---|---|
| `reader/` | The prototype. `raw.go`, `extract.go`: step 1. `join.go`, `loadjoin.go`: step 2. `main.go`: the store, and what to read again. The rest is today's reader with small changes |
| `join/Join.lean` | The first piece of the join, with its proof: `canBe_iff` |
| `table/` | The table format: writers for Go and TypeScript, the decoder and its proofs in `lean/Fmt/`, loaders of other formats, and a test with damaged files |
| `recorder/` | Records what a reader asks the disk, with each answer. `rec.mjs` for Node, `gokey.py` for Go with `strace` |
| `scripts/` | Comparisons with today's reader, line by line |

## How to run
It needs Go, and for the other parts Node, Lean, a C compiler, `libsqlite3` with its header, `strace` and Python 3.

    export TRIAL=<a new folder outside of the repository>
    ./setup.sh                                        # builds what it finds the tools for
    git clone https://github.com/etcd-io/raft $TRIAL/repos/raft

    OUT=$TRIAL/data/raft.part.txt $TRIAL/proto/part3 init $TRIAL/repos/raft . $TRIAL/store/raft
    READER=reader-fix scripts/cmp.sh raft .           # against today's reader
    $TRIAL/proto/part3 update $TRIAL/repos/raft . $TRIAL/store/raft    # after an edit
    python3 -I scripts/fuzz.py raft . 50 1            # random edits for 50 seconds, in a copy
    python3 -I scripts/history.py raft . 100 4        # the last 100 commits, each 4th compared; then hstat.py
    python3 -I scripts/timing.py etcd                 # etcd, prometheus or argo-cd
    scripts/runedits.sh body_leaf new_impl            # edits by hand, in $TRIAL/work/argo-cd, a clone of Argo CD

    DUMP=$TRIAL/data/raft $TRIAL/proto/part3 init $TRIAL/repos/raft . $TRIAL/store/dump
    $TRIAL/proto/join $TRIAL/data/raft.fit $TRIAL/data/raft.flow
    $TRIAL/proto/reader-base $TRIAL/repos/raft > $TRIAL/fmt/out/raft.go.jsonl    # an absolute path
    $TRIAL/proto/fmtbench $TRIAL/fmt/out/raft.go.jsonl $TRIAL/fmt/out/raft.go
    (cd table && ./bench.sh raft.go && python3 brk.py)
    bash recorder/cases.sh; bash recorder/gocases.sh

## What was measured (4 cores, 16 GB)
- 0 lines missing and 0 extra, places included: 50 points in the last 100 commits of raft, etcd, Argo CD and Prometheus, 105
  random edits, 21 edits by hand. Today's reader is taken with `scripts/today.patch`, since one of its results depends on order.
- Seconds after an edit of a body, against today's reader alone: etcd (server) 0.10 and 1.8, Prometheus 0.22 and 5.9, Argo CD
  1.04 and 7.9. After a new field in a struct that many use: 0.30, 1.14 and 4.36.
- The join takes about 0.2 s for Argo CD in Go. The proved piece takes about 15 ms in Lean on the same facts.
- The table: Argo CD 16.3 to 2.9 MB, and 376 to 40 ms from the file to facts in Lean. `decode_encode`, `decode_cut` and
  `decode_changed` are proved. That the writers in Go and TypeScript equal `encode` is not.

## What is open
- **Code that does not compile.** The prototype stops with exit code 3. Its holes need a design of their own.
- **`serves` and Connect** are not in the output, nor `apart`, the lines with `in`, and the calls that extensions ask for.
- **Several modules in one store.** One run reads one module.
- `go.mod` or `go.sum` changed: everything is read again. `GOFLAGS`, `GOOS` and the version of Go are not in the key.
- Export data is 130 MB for Argo CD, because each package repeats the types that it can reach.
- Of the join only `can-be` is proved. The spread of functions in `Join.lean` is there to see its cost.
- The recorder for Go does not see what Git answers, so a change of `.git/info/exclude` is missed.
