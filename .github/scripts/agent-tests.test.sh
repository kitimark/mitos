#!/usr/bin/env bash
# Cases for agent-tests.sh, each on a scratch repository.
set -euo pipefail
script=$(cd "$(dirname "$0")" && pwd)/agent-tests.sh
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
git init -q .
mkdir -p .claude/hooks .claude/scripts .agents/scripts
failed=0

# expect <what> <wanted exit> <wanted line of the output>
expect() {
  local got=0
  git add -A
  "$script" "$work" >"$work/.git/out" 2>&1 || got=$?
  if [ "$got" -ne "$2" ] || ! grep -qxF -- "$3" "$work/.git/out"; then
    failed=1
    printf 'FAIL %s: exit %s, wanted %s and the line [%s]\n' "$1" "$got" "$2" "$3"
    sed 's/^/    /' "$work/.git/out"
  fi
}

echo 'exit 0' >.claude/hooks/a.test.sh
echo 'exit 0' >.claude/scripts/b.test.sh
echo 'raise SystemExit(0)' >.agents/scripts/c.test.py
echo 'exit 1' >.claude/scripts/pstack.test.sh
for name in .claude/hooks/a.test.sh .claude/scripts/b.test.sh .agents/scripts/c.test.py; do
  expect "every test passes" 0 "ok   $name"
done

for name in .claude/hooks/a.test.sh .claude/scripts/b.test.sh .agents/scripts/c.test.py; do
  cp "$name" .git/kept
  case $name in
    *.py) echo 'raise SystemExit("broken here")' >"$name" ;;
    *) printf 'echo broken here\nexit 1\n' >"$name" ;;
  esac
  expect "$name fails" 1 "::error::$name failed. Its log:"
  expect "$name fails, with its log" 1 '    | broken here'
  cp .git/kept "$name"
done

echo 'exit 3' >.claude/hooks/new.test.sh
expect "a new test needs no registration" 1 '::error::.claude/hooks/new.test.sh failed. Its log:'
rm .claude/hooks/*.test.sh
expect "a folder with no test" 1 '::error::Git lists no test for .claude/hooks/*.test.sh'

[ "$failed" -eq 0 ] && echo "agent-tests.test.sh: every case passed"
exit "$failed"
