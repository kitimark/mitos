#!/usr/bin/env bash
# bench.sh <name of the output, as raft.go> [<runs>], in $TRIAL/fmt
L=$(cd "$(dirname "$0")" && pwd)/lean/.lake/build/bin/loader; cd "${TRIAL:?}/fmt"; f=$1; n=${f##*.}
ulimit -s unlimited
SAVE=1 $L out/$f $n mtf 2>&1 | grep region
for i in $(seq ${2:-3}); do for k in jsonl gz mtf fix msgpack sqlite own shared region; do $L out/$f $n $k 2>&1; done; done; ls -l out/$f.region | awk '{print $5}'
