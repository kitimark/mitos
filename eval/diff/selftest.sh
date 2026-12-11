#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
d=$tmp/d
okmod=$'module example.com/app\n\nrequire example.com/lib v1.2.0\n'
okjson='{"Module":{"Path":"example.com/app"},"Require":[{"Path":"example.com/lib","Version":"v1.2.0"}],"Exclude":null,"Replace":null,"Retract":null,"Tool":null}'
escapedmod=$'module example.com/app\n\nrequire (\n\texample.com/lib v1.2.0\n)\n\nrequire "example.com/\\x71" v1.2.0\n'
escapedjson='{"Module":{"Path":"example.com/app"},"Require":[{"Path":"example.com/lib","Version":"v1.2.0"},{"Path":"example.com/q","Version":"v1.2.0"}],"Exclude":null,"Replace":null,"Retract":null,"Tool":null}'
pairmod=$'module example.com/app\n\nrequire (\n\texample.com/a v1.0.0\n\texample.com/b v1.0.0\n)\n'
swappedjson='{"Module":{"Path":"example.com/app"},"Require":[{"Path":"example.com/b","Version":"v1.0.0"},{"Path":"example.com/a","Version":"v1.0.0"}],"Exclude":null,"Replace":null,"Retract":null,"Tool":null}'

fresh() {
  rm -rf "$d"
  mkdir -p "$d/cases"
  echo 1.24.7 > "$d/.go-version"
  : > "$d/triage.tsv"
  : > "$d/pins.tsv"
}
pin() {
  mkdir -p "$d/cases/$1"
  printf '%s' "$2" > "$d/cases/$1/module.mod"
  printf '%s' "$3" > "$d/cases/$1/module.json"
  printf '%s\tex.com/%s\tv1.0.0\th1:x\t-\tMIT\n' "$1" "$1" >> "$d/pins.tsv"
}
expect() {
  want=$1 needle=$2
  shift 2
  got=0
  lake --dir eval/diff exe mitos-diff "$d" "$@" > "$tmp/out" 2> "$tmp/err" || got=$?
  if [ "$got" != "$want" ]; then
    echo "FAIL $needle: exit $got, wanted $want" >&2
    cat "$tmp/out" "$tmp/err" >&2
    exit 1
  fi
  if ! grep -qF -- "$needle" "$tmp/out" "$tmp/err"; then
    echo "FAIL: no '$needle' in the output" >&2
    cat "$tmp/out" "$tmp/err" >&2
    exit 1
  fi
  echo "ok: exit $want, $needle"
}

fresh; pin ok "$okmod" "$okjson"
expect 0 "Stale triage lines: none."

fresh; pin escaped "$escapedmod" "$escapedjson"
expect 1 "$(printf 'escaped\tonly-in-go\trequire\texample.com/q\t#?')"

printf 'escaped\tonly-in-go\trequire\texample.com/q\t#7\n' > "$d/triage.tsv"
expect 0 "(#7)"

fresh; pin ok "$okmod" "$okjson"
printf 'ok\tonly-in-go\trequire\texample.com/gone\t#7\n' > "$d/triage.tsv"
expect 1 "Stale triage lines, which match no mismatch"

fresh; pin pair "$pairmod" "$swappedjson"
expect 1 "require: shared paths in another order"

fresh; pin ok "$okmod" "$okjson"; rm "$d/cases/ok/module.json"
expect 2 "module.json"

fresh; pin ok "$okmod" "$okjson"
printf 'ok\tsideways\trequire\tx\t#1\n' > "$d/triage.tsv"
expect 2 "triage.tsv:1"

fresh; pin ok "$okmod" "$okjson"; mkdir "$d/cases/stray"
expect 2 "cases/ holds"

mkdir -p "$tmp/bin"
cat > "$tmp/bin/go" <<'GO'
#!/usr/bin/env bash
if [ "$1 $2" = "env GOVERSION" ]; then echo "${FAKE_GO_VERSION:-go1.24.7}"; exit 0; fi
if grep -q reject-me "$4"; then echo "go: errors parsing $4: unknown block type: ignore" >&2; exit 1; fi
printf '%s' "$FAKE_GO_JSON"
GO
chmod +x "$tmp/bin/go"
export FAKE_GO_JSON="$okjson"

fresh; pin ok "$okmod" '{}'
PATH="$tmp/bin:$PATH" FAKE_GO_VERSION=go1.25.0 expect 2 "--refresh needs go1.24.7" --refresh
[ "$(cat "$d/cases/ok/module.json")" = '{}' ] || { echo "FAIL: --refresh wrote with the wrong Go" >&2; exit 1; }

fresh; pin ok "$okmod" '{}'; pin bad $'module example.com/bad\nreject-me\n' '{}'
PATH="$tmp/bin:$PATH" expect 2 "bad: go1.24.7 rejects ex.com/bad@v1.0.0" --refresh

fresh; pin ok "$okmod" '{}'
PATH="$tmp/bin:$PATH" expect 0 "Stale triage lines: none." --refresh
[ "$(cat "$d/cases/ok/module.json")" = "$okjson" ] || { echo "FAIL: --refresh did not write Go's bytes" >&2; exit 1; }

mixedjson='{"Module":{"Path":"example.com/app"},"Require":[{"Path":"example.com/b","Version":"v1.0.0"},{"Path":"example.com/a","Version":"v1.0.0"},{"Path":"example.com/c","Version":"v1.0.0"}],"Exclude":null,"Replace":null,"Retract":null,"Tool":null}'
fresh; pin mixed "$pairmod" "$mixedjson"
expect 1 "require: shared paths in another order"
grep -qF "require \`example.com/c\`: only in Go" "$tmp/out"
printf 'mixed\tonly-in-go\trequire\texample.com/c\t#7\n' > "$d/triage.tsv"
expect 1 "$(printf 'mixed\torder\trequire\t-\t#?')"
printf 'mixed\torder\trequire\t-\t#8\n' >> "$d/triage.tsv"
expect 0 "Stale triage lines: none."
