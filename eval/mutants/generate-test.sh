#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
cd "$root"
export PATH="${HOME}/.elan/bin:${PATH}"
exe="$root/eval/mutants/.lake/build/bin/mitos-mutants"
file=${1:-core/Mitos/Impl/Resolve.lean}

fail() {
  echo "FAIL: $*" >&2
  exit 1
}

lake --dir eval/mutants build >/dev/null

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
before=$(git status --porcelain -- eval/mutants/cases)

"$exe" --generate "$file" --out "$tmp/a" > "$tmp/a.out"
"$exe" --generate "$file" --out "$tmp/b" > "$tmp/b.out"
n=$(ls "$tmp/a" | wc -l)
test "$n" -gt 0 || fail "no candidates written"
diff -r "$tmp/a" "$tmp/b" || fail "two runs wrote different folders"
diff <(sed "s#$tmp/a#OUT#" "$tmp/a.out") <(sed "s#$tmp/b#OUT#" "$tmp/b.out") || fail "two runs printed different reports"

for d in "$tmp"/a/*/; do
  test "$(ls "$d")" = "mutant" || fail "$d holds more than a mutant file"
  grep -q '^survives=unjudged generated candidate$' "$d/mutant" || fail "$d claims a verdict"
  test "$(grep -c '^find=' "$d/mutant")" = 1 || fail "$d does not hold exactly one edit"
done

"$exe" --generate "$file" --seed 7 --limit 5 --out "$tmp/c" > /dev/null
"$exe" --generate "$file" --seed 7 --limit 5 --out "$tmp/d" > /dev/null
diff -r "$tmp/c" "$tmp/d" || fail "a fixed --seed and --limit gave different folders"
test "$(ls "$tmp/c" | wc -l)" = 5 || fail "--limit 5 did not write 5"
"$exe" --generate "$file" --seed 8 --limit 5 --out "$tmp/e" > /dev/null
if diff -rq "$tmp/c" "$tmp/e" >/dev/null; then fail "--seed 7 and --seed 8 picked the same 5"; fi

for i in 0 1 2; do "$exe" --generate "$file" --shard "$i/3" --out "$tmp/s$i" > /dev/null; done
shards=$(for i in 0 1 2; do ls "$tmp/s$i"; done | sort)
test "$shards" = "$(ls "$tmp/a" | sort)" || fail "the three shards do not make the whole set"
test "$(echo "$shards" | uniq -d | wc -l)" = 0 || fail "a candidate is in two shards"

if "$exe" --generate "$file" --out eval/mutants/cases/x > /dev/null 2>&1; then
  fail "--out inside cases/ was accepted"
fi
if "$exe" --generate core/Mitos/Proofs/Resolve/Basic.lean --out "$tmp/p" > /dev/null 2>&1; then
  fail "a Proofs file was accepted"
fi
test "$before" = "$(git status --porcelain -- eval/mutants/cases)" || fail "eval/mutants/cases/ changed"
echo "generate-test: $n candidates for $file, identical on a second run, shards partition them"
