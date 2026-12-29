# usage: racy.sh <dir> <mitos>. A false PASSED: an edit of the same size in the second of the last `git add`.
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_SYSTEM=/dev/null
rm -rf "$1"; mkdir -p "$1"; cd "$1"; git init -q -b main; git config user.name t; git config user.email t@e.invalid
printf 'exit 0\n' > c.sh; git add -A; git commit -qm x; sleep 1.1; "$2" run "bash c.sh"
python3 -c "
import time; t=time.time(); time.sleep(1-t%1+0.02)"
touch c.sh; git add -A; printf 'exit 1\n' > c.sh; sleep 1.2
"$2" run "bash c.sh"; echo "mitos exit $?"; bash c.sh; echo "true exit $?"
cp .git/index i1; cp -p .git/index i2
for i in i1 i2; do GIT_INDEX_FILE=$PWD/$i git add c.sh; echo "$i $(GIT_INDEX_FILE=$PWD/$i git ls-files -s c.sh)"; done; git hash-object c.sh
