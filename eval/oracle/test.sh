#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export GOTOOLCHAIN=local GOWORK=off GOENV=off GOFLAGS='' GOPROXY=off CGO_ENABLED=0
root=$(cd "$here/../.." && pwd)
export MITOS_ROOT="$root"
# One run for every fixture, so each repository and commit is cloned once.
upstream=()
for fixture in "$here"/testdata/upstream/*/; do upstream+=("${fixture%/}"); done
"$here/trace/fetch-pins.sh" "$here/trace/testdata/kubernetes" "$here/leanimport/testdata/mitos" \
  "$here/leandecl/testdata/mitos" "$here/leanimpact/testdata/mitos" "${upstream[@]}" > /dev/null
echo "ok: the pinned Kubernetes and grpc files of trace/ are here"
echo "ok: the pinned Mitos, Mathlib and Batteries files of leanimport/ are here"
echo "ok: the pinned Mitos and Batteries files of leandecl/ are here"
echo "ok: the pinned upstream files of testdata/upstream/ are here"
echo "ok: the pinned Mitos, Mathlib and Batteries files of leanimpact/ are here"
(cd "$here" && go vet ./... && go test -count=1 ./...)
if command -v lean > /dev/null; then
  (cd "$here" && LEAN_COMPARE=1 go test -count=1 -run '^TestLean$' ./leanimport ./leanimpact ./leandecl)
  echo "ok: the labels of leanimport/ and leanimpact/ agree with the header parsers of $(cd "$here" && lean --version)"
  echo "ok: the labels of leandecl/ agree with what that Lean records for the cases fixture"
elif [ -n "${CI:-}" ]; then
  echo "FAIL: CI has no lean to compare the labels of leanimport/, leanimpact/ and leandecl/ with" >&2
  exit 1
else
  echo "skip: lean is not installed, so the labels of leanimport/, leanimpact/ and leandecl/ are not compared with it"
fi
if command -v shellcheck > /dev/null; then
  shellcheck "$here/refresh.sh" "$here/test.sh" "$here/trace/fetch-pins.sh"
  echo "ok: shellcheck"
else
  echo "skip: shellcheck is not installed"
fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail() { echo "FAIL: $1" >&2; cat "$tmp/err" >&2 2> /dev/null || true; exit 1; }

for golden in "$here"/testdata/*/want.tsv; do
  [ "$(head -n 1 "$golden")" = "$(printf '# case\ttype\tfield=text...')" ] || fail "$golden: line 1 is not the header"
  tail -n +2 "$golden" | LC_ALL=C sort -c -u || fail "$golden: rows are not LC_ALL=C sort -u order"
done
echo "ok: every golden is a header and rows in LC_ALL=C sort -u order"

mkdir -p "$tmp/Models/GhaUses"
cp -r "$here/testdata/GhaUses" "$tmp/Models/GhaUses/Corpus"
rm "$tmp/Models/GhaUses/Corpus/want.tsv"
rows=$(($(wc -l < "$here/testdata/GhaUses/want.tsv") - 1))
cases=$(find "$tmp/Models/GhaUses/Corpus/cases" -type f | wc -l)
tool="lean $(sed 's/.*:v//' "$root/lean-toolchain"), L4YAML $(sed -n 's/^rev=\(.\{8\}\).*/\1/p' "$root/gate/vendor/l4yaml/PIN")"
"$here/refresh.sh" "$tmp/Models/GhaUses/Corpus" > "$tmp/out"
grep -Fqx "GhaUses: $cases cases, $rows rows, written ($tool)" "$tmp/out" || fail "refresh.sh did not write GhaUses"
cmp "$tmp/Models/GhaUses/Corpus/expected.tsv" "$here/testdata/GhaUses/want.tsv" || fail "refresh.sh wrote other bytes"
"$here/refresh.sh" "$tmp/Models/GhaUses/Corpus" > "$tmp/out"
grep -Fqx "GhaUses: $cases cases, $rows rows, unchanged ($tool)" "$tmp/out" || fail "a second run was not unchanged"
[ "$(find "$tmp/Models/GhaUses/Corpus" -mindepth 1 -maxdepth 1 -printf '%f\n' | LC_ALL=C sort | tr '\n' ' ')" = 'cases expected.tsv pins.tsv ' ] || fail "refresh.sh left another file in the corpus"
echo "ok: refresh.sh writes the golden, a second run changes nothing, and no other file is written"

cp "$tmp/Models/GhaUses/Corpus/expected.tsv" "$tmp/golden"
sed -i '/^steps\tgha.uses\tvalue=actions\/setup-go@v5$/d' "$tmp/Models/GhaUses/Corpus/expected.tsv"
cp "$tmp/Models/GhaUses/Corpus/expected.tsv" "$tmp/drifted"
got=0
"$here/refresh.sh" --check "$tmp/Models/GhaUses/Corpus" > "$tmp/out" 2> "$tmp/err" || got=$?
[ "$got" = 1 ] || fail "refresh.sh --check on a drifted corpus exited $got, wanted 1"
grep -Eq "^GhaUses: .* differs \(" "$tmp/out" || fail "--check did not say differs"
grep -qx '+steps	gha.uses	value=actions/setup-go@v5' "$tmp/out" || fail "--check printed no diff line"
cmp "$tmp/Models/GhaUses/Corpus/expected.tsv" "$tmp/drifted" || fail "--check wrote"
"$here/refresh.sh" "$tmp/Models/GhaUses/Corpus" > /dev/null
"$here/refresh.sh" --check "$tmp/Models/GhaUses/Corpus" > "$tmp/out"
grep -Eq "^GhaUses: .* unchanged \(" "$tmp/out" || fail "--check on a refreshed corpus was not unchanged"
cmp "$tmp/Models/GhaUses/Corpus/expected.tsv" "$tmp/golden" || fail "the plain run did not restore the golden"
echo "ok: refresh.sh --check exits 1 with a diff and writes nothing, and exits 0 on a refreshed corpus"

got=0
"$here/refresh.sh" 2> "$tmp/err" > /dev/null || got=$?
[ "$got" = 2 ] || fail "refresh.sh with no corpus exited $got, wanted 2"
grep -q '^usage: ' "$tmp/err" || fail "no usage message"
printf 'left as it was\n' > "$tmp/sentinel"
cp "$tmp/sentinel" "$tmp/Models/GhaUses/Corpus/expected.tsv"
for args in "$tmp/Models/GhaUses/Corpus --check" "$tmp/Models/GhaUses/Corpus -x" "--check $tmp/Models/GhaUses/Corpus --check"; do
  got=0
  # shellcheck disable=SC2086 # each case is split into its arguments on purpose
  "$here/refresh.sh" $args 2> "$tmp/err" > "$tmp/out" || got=$?
  [ "$got" = 2 ] || fail "refresh.sh $args exited $got, wanted 2"
  grep -q '^usage: ' "$tmp/err" || fail "refresh.sh $args printed no usage message"
  [ ! -s "$tmp/out" ] || fail "refresh.sh $args printed a summary"
  cmp "$tmp/Models/GhaUses/Corpus/expected.tsv" "$tmp/sentinel" || fail "refresh.sh $args wrote the corpus"
done
"$here/refresh.sh" "$tmp/Models/GhaUses/Corpus" > /dev/null
echo "ok: refresh.sh without --check needs a corpus, and refuses a later argument that starts with -"

tree="$tmp/tree"
mkdir -p "$tree/eval/diff" "$tree/eval/oracle" "$tree/examples/acme/Models/GoImport" "$tree/examples/acme/Models/GoMod/Corpus" "$tree/examples/acme/Models/ToyRequire/Corpus"
cp "$here/../diff/.go-version" "$tree/eval/diff/"
cp "$here/refresh.sh" "$here/go.mod" "$here"/*.go "$here"/*.lean "$tree/eval/oracle/"
# A Lake workspace that holds its own copy of the vendored parser, sources and build.
mkdir -p "$tree/gate/vendor" "$tree/.lake/build/lib/lean" "$tree/.lake/build/ir"
cp "$root/lakefile.toml" "$root/lake-manifest.json" "$root/lean-toolchain" "$tree/"
ln -s "$root/core" "$tree/core"
cp -r "$root/gate/vendor/l4yaml" "$tree/gate/vendor/"
cp -r "$root/.lake/build/lib/lean/L4YAML" "$tree/.lake/build/lib/lean/"
cp -r "$root/.lake/build/ir/L4YAML" "$tree/.lake/build/ir/"
rm "$tree"/eval/oracle/*_test.go
cp -r "$tmp/Models/GhaUses" "$tree/examples/acme/Models/GhaUses"
cp -r "$here/testdata/GoImport" "$tree/examples/acme/Models/GoImport/Corpus"
rm "$tree/examples/acme/Models/GoImport/Corpus/want.tsv"
"$tree/eval/oracle/refresh.sh" "$tree/examples/acme/Models/GoImport/Corpus" > /dev/null
"$tree/eval/oracle/refresh.sh" --check > "$tmp/out"
grep -c ' unchanged (' "$tmp/out" | grep -qx 2 || fail "--check with no corpus did not cover GhaUses and GoImport"
grep -qx 'ToyRequire: not refreshed, its expected.tsv is written by hand' "$tmp/out" || fail "--check with no corpus skipped ToyRequire"
grep -qx 'GoMod: not refreshed, eval/diff --refresh writes it' "$tmp/out" || fail "--check with no corpus skipped GoMod"
echo x >> "$tree/examples/acme/Models/GoImport/Corpus/expected.tsv"
got=0
"$tree/eval/oracle/refresh.sh" --check > "$tmp/out" 2> "$tmp/err" || got=$?
[ "$got" = 1 ] || fail "--check with no corpus on a drifted tree exited $got, wanted 1"
grep -Eq '^GoImport: .* differs \(' "$tmp/out" || fail "--check with no corpus did not report the drifted GoImport"
grep -Eq '^GhaUses: .* unchanged \(' "$tmp/out" || fail "--check with no corpus did not report GhaUses"
scanner="$tree/gate/vendor/l4yaml/L4YAML/Scanner/Scanner.lean"
cp "$scanner" "$tmp/scanner"
echo '-- changed' >> "$scanner"
got=0
"$tree/eval/oracle/refresh.sh" "$tree/examples/acme/Models/GhaUses/Corpus" 2> "$tmp/err" > /dev/null || got=$?
[ "$got" = 2 ] || fail "refresh.sh with an L4YAML that is not built from its sources exited $got, wanted 2"
grep -qF 'the vendored L4YAML is not built from its sources' "$tmp/err" || fail "no L4YAML message"
cp "$tmp/scanner" "$scanner"
"$tree/eval/oracle/refresh.sh" "$tree/examples/acme/Models/GhaUses/Corpus" > /dev/null || fail "refresh.sh refused the L4YAML that is built from its sources"
echo "ok: refresh.sh refuses an L4YAML that is not built from its sources"
snapshot() { find "$tree/examples" -exec stat -c '%n %F %s %Y' {} + | LC_ALL=C sort; find "$tree/examples" -type f -exec sha256sum {} + | LC_ALL=C sort; }
snapshot > "$tmp/before"
got=0
"$tree/eval/oracle/refresh.sh" 2> "$tmp/err" > "$tmp/out" || got=$?
[ "$got" = 2 ] || fail "a plain run with no corpus in a tree with corpora exited $got, wanted 2"
grep -q '^usage: ' "$tmp/err" || fail "a plain run with no corpus printed no usage message"
snapshot > "$tmp/after"
cmp "$tmp/before" "$tmp/after" || fail "a plain run with no corpus changed the tree's corpora"
rm -r "${tree:?}/examples/acme/Models"/*
got=0
"$tree/eval/oracle/refresh.sh" --check 2> "$tmp/err" > /dev/null || got=$?
[ "$got" = 2 ] || fail "--check with no corpus anywhere exited $got, wanted 2"
echo "ok: refresh.sh --check with no corpus covers every examples/acme/Models/*/Corpus, and a plain run with no corpus writes none of them"

mkdir -p "$tmp/bin"
REAL_GO=$(command -v go)
export REAL_GO
cat > "$tmp/bin/go" <<'GO'
#!/usr/bin/env bash
if [ "$1 $2" = "env GOVERSION" ]; then
  [ "$PWD" = / ] && exec "$REAL_GO" "$@"
  echo go1.98.0
  exit 0
fi
exec "$REAL_GO" "$@"
GO
chmod +x "$tmp/bin/go"
mkdir -p "$tmp/elsewhere"
(cd "$tmp/elsewhere" && PATH="$tmp/bin:$PATH" "$here/refresh.sh" "$tmp/Models/GhaUses/Corpus" > "$tmp/out" 2> "$tmp/err") || fail "refresh.sh asked go for its version from the caller's directory"
echo "ok: refresh.sh asks go for its version from /"

cat > "$tmp/bin/go" <<'GO'
#!/usr/bin/env bash
if [ "$1 $2" = "env GOVERSION" ]; then echo go1.99.0; exit 0; fi
exec "$REAL_GO" "$@"
GO
printf 'left as it was\n' > "$tmp/Models/GhaUses/Corpus/expected.tsv"
got=0
PATH="$tmp/bin:$PATH" "$here/refresh.sh" "$tmp/Models/GhaUses/Corpus" 2> "$tmp/err" > /dev/null || got=$?
[ "$got" = 2 ] || fail "refresh.sh with the wrong Go exited $got, wanted 2"
grep -qF "needs go$(tr -d '[:space:]' < "$here/../diff/.go-version") (eval/diff/.go-version); go env GOVERSION printed go1.99.0" "$tmp/err" || fail "no Go version message"
[ "$(cat "$tmp/Models/GhaUses/Corpus/expected.tsv")" = 'left as it was' ] || fail "refresh.sh wrote with the wrong Go"
echo "ok: refresh.sh refuses another Go and writes nothing"

got=0
"$here/refresh.sh" "$here/testdata/GhaUses" 2> "$tmp/err" > /dev/null || got=$?
[ "$got" = 2 ] || fail "refresh.sh on a fixture directory exited $got, wanted 2"
[ ! -e "$here/testdata/GhaUses/expected.tsv" ] || fail "refresh.sh wrote into the fixtures"
echo "ok: refresh.sh refuses a fixture directory, so no golden is written by the tool it tests"

pin="$tmp/pin"
mkdir -p "$pin/fixture"
git init -q "$pin/up"
printf 'pinned\n' > "$pin/up/a.go"
git -C "$pin/up" add a.go
git -C "$pin/up" -c user.name=t -c user.email=t@example.test commit -qm a
commit=$(git -C "$pin/up" rev-parse HEAD)
blob=$(git -C "$pin/up" rev-parse HEAD:a.go)
pins() { printf '# header\nup\t%s\t%s\t%s\t%s\t-\n' "$1" "$commit" "$2" "$3" > "$pin/fixture/pins.tsv"; }
fetch() { FETCH_RETRY_DELAY=0 "$here/trace/fetch-pins.sh" "$pin/fixture" > "$tmp/out" 2> "$tmp/err"; }
refuses() {
  if fetch; then fail "fetch-pins.sh accepted $1"; fi
  grep -qF "$2" "$tmp/err" || fail "fetch-pins.sh gave no message for $1"
  [ ! -e "$pin/fixture/repos" ] || fail "fetch-pins.sh wrote a file for $1"
}
pins "file://$pin/up" a.go 0000000000000000000000000000000000000000
refuses "another blob" "and pins.tsv has 0000000000000000000000000000000000000000"
pins "file://$pin/up" b.go "$blob"
refuses "a missing path" "has no b.go at $commit"
pins "file://$pin/none" a.go "$blob"
refuses "an unreachable repository" "cannot fetch file://$pin/none at $commit after 3 attempts"
pins "file://$pin/up" a.go "$blob"
fetch || fail "fetch-pins.sh failed on a good pin"
cmp "$pin/up/a.go" "$pin/fixture/repos/up/a.go" || fail "fetch-pins.sh wrote other bytes"
echo changed > "$pin/fixture/repos/up/a.go"
fetch || fail "fetch-pins.sh failed on a changed file"
cmp "$pin/up/a.go" "$pin/fixture/repos/up/a.go" || fail "fetch-pins.sh kept a changed file"
mkdir -p "$pin/second" && cp "$pin/fixture/pins.tsv" "$pin/second/" && rm -rf "$pin/fixture/repos"
GIT_TRACE2_EVENT="$tmp/trace2" FETCH_RETRY_DELAY=0 "$here/trace/fetch-pins.sh" "$pin/fixture" "$pin/second" > "$tmp/out" ||
  fail "fetch-pins.sh failed on two fixtures"
for f in fixture second; do
  cmp "$pin/up/a.go" "$pin/$f/repos/up/a.go" || fail "fetch-pins.sh did not fetch the file of both fixtures"
done
[ "$(grep -c '"argv":\["[^"]*git","init",' "$tmp/trace2")" = 1 ] || fail "fetch-pins.sh cloned one commit more than once"
rm -rf "$pin/up"
fetch || fail "fetch-pins.sh needs the network when every file is here"
echo "ok: fetch-pins.sh refuses another blob, a missing path and an unreachable repository, restores a changed file, reuses a good one, and clones a commit of two fixtures once"

python3 "$here/mutants.py" "$here" "$tmp/mutants"
echo "ok: every planted mutant is caught"
