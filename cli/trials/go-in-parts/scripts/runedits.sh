#!/bin/bash
# each edit stays, so the store has to follow a history
S=${TRIAL:?}; H=$(cd "$(dirname "$0")" && pwd); W=$S/work/${WK:-argo-cd}; cd $W; [ -n "$KEEP" ] || { git checkout -q .; git clean -fdq util; }
[ -n "$KEEP" ] || { rm -rf $S/store/${ED:-edits}; $S/proto/part3 init $W . $S/store/${ED:-edits} | cut -c1-200; }
for e in "$@"; do
  python3 -I $H/edits.py $e || exit 1
  OUT=$S/tmp/${ED:-e}.part $S/proto/part3 update $W . $S/store/${ED:-edits} > $S/tmp/${ED:-e}.log 2>&1; tail -1 $S/tmp/${ED:-e}.log > $S/tmp/${ED:-e}.last; grep -v "^changed" $S/tmp/${ED:-e}.log | cut -c1-200
  b=$( { time ONLYMOD=. $S/proto/reader-fix $W > $S/tmp/${ED:-e}.base.jsonl; } 2>&1 | grep real | cut -f2)
  python3 -I $H/norm.py $S/tmp/${ED:-e}.base.jsonl $S/tmp/${ED:-e}.base; LC_ALL=C sort -o $S/tmp/${ED:-e}.base $S/tmp/${ED:-e}.base; LC_ALL=C sort -o $S/tmp/${ED:-e}.part $S/tmp/${ED:-e}.part
  echo "$e: lines $(wc -l < $S/tmp/${ED:-e}.base) missing $(LC_ALL=C comm -23 $S/tmp/${ED:-e}.base $S/tmp/${ED:-e}.part | wc -l) extra $(LC_ALL=C comm -13 $S/tmp/${ED:-e}.base $S/tmp/${ED:-e}.part | wc -l) moved-from-before $( [ -f $S/tmp/${ED:-e}.prev ] && LC_ALL=C comm -3 $S/tmp/${ED:-e}.prev $S/tmp/${ED:-e}.base | wc -l) full-read $b"; sed 's/^/    /' $S/tmp/${ED:-e}.last
  LC_ALL=C comm -3 $S/tmp/${ED:-e}.base $S/tmp/${ED:-e}.part | head -4 | cut -c1-220
  cp $S/tmp/${ED:-e}.base $S/tmp/${ED:-e}.prev
done
