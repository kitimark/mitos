# build all, then the cases, then raft; stops at the first failure
set -e; P=${IR_WORK:?a folder for clones and results}; . $P/env.sh; export GOTOOLCHAIN=go1.27.5; cd $P/build/next/cli
(cd readers/go && go vet . && go build -o $P/poc/ir-go-27 .)
lake build mitos-ir > $P/poc/log/build.txt 2>&1 || { grep -A12 'error:' $P/poc/log/build.txt | head -${1:-50}; exit 1; }
M=$PWD/.lake/build/bin/mitos-ir; cd $P/repos/raft
(API=1 EXACT=1 $M reach $P/poc/ir-go-27 . --links x > $P/poc/log/exact-raft.txt; python3 $P/poc/cmp.py $P/poc/log/exact-raft.txt $P/poc/log/vta-raft.txt) > $P/poc/log/r.txt 2>&1 &
EXACT=1 timeout 300 python3 $P/poc/allgo.py; wait; cat $P/poc/log/r.txt
