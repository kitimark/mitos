#!/usr/bin/env bash
set -u

root=$(cd "$(dirname "$0")/.." && pwd)
(cd "$root" && lake build mitos-gate >/dev/null) || { echo "FAIL lake build mitos-gate"; exit 1; }
gate=$root/.lake/build/bin/mitos-gate
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
pass=0
fail=0
api=https://api.github.com/repos

run() {
  code=0
  "$gate" land-closes "$@" >"$tmp/out" 2>"$tmp/err" || code=$?
}
expect() {
  local name=$1 want_code=$2 want_out=$3 want_err=${4:-}
  if [ "$code" = "$want_code" ] && [ "$(cat "$tmp/out")" = "$want_out" ] \
    && { [ -z "$want_err" ] || grep -qF -- "$want_err" "$tmp/err"; }; then
    pass=$((pass + 1))
  else
    echo "FAIL $name: exit $code, stdout [$(cat "$tmp/out")], stderr [$(cat "$tmp/err")]"
    fail=$((fail + 1))
  fi
}
pull() { jq -n --argjson n "$1" --arg b "$2" '{number: $n, body: $b, title: "x"}' >"$tmp/pull.json"; }
issue() {
  jq -n --argjson n "$1" --arg s "$2" --arg u "$api/${3:-kitimark/mitos}" \
    '{number: $n, repository_url: $u, state: $s, title: "x"}' >"$tmp/issues/issue-$1.json"
}
fresh() { rm -rf "$tmp/issues"; mkdir -p "$tmp/issues"; }

pull 7 $'<!-- marker -->\r\nCloses #509, fixes kitimark/mitos#485.\r\n\r\nPart of #179\r\n- Resolves #12\r\nCloses other/mitos#13'
run kitimark/mitos "$tmp/pull.json"
expect named-from-the-body 0 '{"named":[509,485,12],"pr":7}'

fresh
issue 509 open
issue 485 closed
issue 12 open
run kitimark/mitos "$tmp/pull.json" "$tmp/issues"
expect closes-the-open-ones 0 '{"closes":[509,12],"named":[509,485,12],"pr":7}'

fresh
issue 509 open
run kitimark/mitos "$tmp/pull.json" "$tmp/issues"
expect an-issue-not-found-is-not-closed 0 '{"closes":[509],"named":[509,485,12],"pr":7}'

fresh
issue 509 open
jq '. + {pull_request: {url: "x"}}' "$tmp/issues/issue-509.json" >"$tmp/p.json"
mv "$tmp/p.json" "$tmp/issues/issue-509.json"
issue 485 open other/mitos
issue 12 open
jq '.number = 13' "$tmp/issues/issue-12.json" >"$tmp/p.json"
mv "$tmp/p.json" "$tmp/issues/issue-12.json"
run kitimark/mitos "$tmp/pull.json" "$tmp/issues"
expect a-pull-another-repository-or-another-number-is-not-closed 0 '{"closes":[],"named":[509,485,12],"pr":7}'

run kitimark/mitos "$tmp/pull.json" "$tmp/no-such-folder"
expect a-missing-folder-is-refused 1 '' 'is not a folder'

fresh
issue 509 open
jq 'del(.repository_url)' "$tmp/issues/issue-509.json" >"$tmp/p.json"
mv "$tmp/p.json" "$tmp/issues/issue-509.json"
run kitimark/mitos "$tmp/pull.json" "$tmp/issues"
expect an-issue-of-another-shape-is-refused 1 '' 'issue 509: repository_url: missing'
echo 'not JSON' >"$tmp/issues/issue-509.json"
run kitimark/mitos "$tmp/pull.json" "$tmp/issues"
expect an-issue-not-json-is-refused 1 '' 'issue 509 is not JSON'

echo '{"number": 8, "body": null}' >"$tmp/pull.json"
run kitimark/mitos "$tmp/pull.json"
expect a-null-body-names-none 0 '{"named":[],"pr":8}'
echo '{"number": 8}' >"$tmp/pull.json"
run kitimark/mitos "$tmp/pull.json"
expect a-missing-body-is-refused 1 '' 'body: missing'
echo '{"number": 8, "body": 5}' >"$tmp/pull.json"
run kitimark/mitos "$tmp/pull.json"
expect a-body-of-another-type-is-refused 1 '' 'body: expected a string or null'
echo '{"number": -8, "body": ""}' >"$tmp/pull.json"
run kitimark/mitos "$tmp/pull.json"
expect a-number-of-another-type-is-refused 1 '' 'number: expected a natural number'

pull 9 'Closes #1'
run 'kitimark/mitos/x' "$tmp/pull.json"
expect a-bad-repository-name-is-usage 2 '' 'is not a repository name'
run kitimark/mitos
expect too-few-arguments-is-usage 2 '' 'land-closes takes'
run kitimark/mitos "$tmp/pull.json" "$tmp/issues" extra
expect too-many-arguments-is-usage 2 '' 'land-closes takes'

pull 10 "$(printf 'Closes #%s\n' 1 2 3 4 5 6 7 8 9 10 11)"
run kitimark/mitos "$tmp/pull.json"
expect more-than-ten-name-none 0 '{"named":[],"pr":10}'

pull 11 $'Closes #4\na\r\r    Closes #5'
run kitimark/mitos "$tmp/pull.json"
expect a-lone-carriage-return-stops-reading 0 '{"named":[4],"pr":11}'

echo "$pass passed, $fail failed"
[ "$fail" -eq 0 ]
