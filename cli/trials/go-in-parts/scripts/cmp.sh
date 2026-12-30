#!/bin/bash
# cmp.sh <repo> <mod> : baseline of today against OUT of the prototype
S=${TRIAL:?}; H=$(cd "$(dirname "$0")" && pwd); r=$1; m=$2; repo=${3:-$S/repos/$r}
(time ONLYMOD=$m $S/proto/${READER:-reader-base} $repo > $S/data/$r.base.jsonl) 2>&1 | grep real
python3 -I $H/norm.py $S/data/$r.base.jsonl $S/data/$r.base.txt
LC_ALL=C sort -o $S/data/$r.base.txt $S/data/$r.base.txt; LC_ALL=C sort -o $S/data/$r.part.txt $S/data/$r.part.txt
echo "base $(wc -l < $S/data/$r.base.txt) part $(wc -l < $S/data/$r.part.txt) only-base $(LC_ALL=C comm -23 $S/data/$r.base.txt $S/data/$r.part.txt | wc -l) only-part $(LC_ALL=C comm -13 $S/data/$r.base.txt $S/data/$r.part.txt | wc -l)"
cut -f1-3,5,6 $S/data/$r.base.txt | LC_ALL=C sort -u > $S/tmp/a.$r; cut -f1-3,5,6 $S/data/$r.part.txt | LC_ALL=C sort -u > $S/tmp/b.$r
echo "without places: only-base $(LC_ALL=C comm -23 $S/tmp/a.$r $S/tmp/b.$r | tee $S/data/$r.onlybase | wc -l) only-part $(LC_ALL=C comm -13 $S/tmp/a.$r $S/tmp/b.$r | tee $S/data/$r.onlypart| wc -l)"
