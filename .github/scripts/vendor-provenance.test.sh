#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
fail() { printf 'FAIL %s\n' "$*" >&2; exit 1; }
case "$*" in
  '') offline=false ;;
  --offline) offline=true ;;
  *) fail 'usage: vendor-provenance.test.sh [--offline]' ;;
esac
# The rules job has no Lean. Its fake upstream is seeded from the checkout,
# so anchor the reviewed bytes independently of both that seed and the gate
# linked with those bytes. The separate real network check still runs on changes.
reviewed() {
  local digest
  digest=$(sha256sum < "$1") || return 1
  [ "${digest%% *}" = 16ffab7045a7470b04d8b7ebb14859178fb39c862104ed79b787235c56cba852 ]
}
mkdir -p "$work/clean/gate/vendor" "$work/clean/.github/scripts" "$work/upstream"
cp -a "$root/gate/vendor/l4yaml" "$work/clean/gate/vendor/"
cp "$root/.github/scripts/vendor-provenance.sh" "$work/clean/.github/scripts/"
cp "$root/lean-toolchain" "$work/clean/"
cp -a "$root/gate/vendor/l4yaml/L4YAML" "$root/gate/vendor/l4yaml/LICENSE" "$work/upstream/"
# Upstream's lean-toolchain is the PIN's, which may be older than mitos's own (#1329).
sed -n 's/^toolchain=//p' "$root/gate/vendor/l4yaml/PIN" > "$work/upstream/lean-toolchain"
pinned_branch=$(sed -n 's/^branch=//p' "$root/gate/vendor/l4yaml/PIN")
git -C "$work/upstream" init -q -b "$pinned_branch"
git -C "$work/upstream" add .
git -C "$work/upstream" -c user.name=vendor-test -c user.email=vendor-test@invalid commit -qm fixture
rev=$(git -C "$work/upstream" rev-parse HEAD)
sed -i "s/^rev=.*/rev=$rev/" "$work/clean/gate/vendor/l4yaml/PIN"
export GIT_CONFIG_GLOBAL="$work/gitconfig" GIT_CONFIG_NOSYSTEM=1
git config --file "$GIT_CONFIG_GLOBAL" "url.$work/upstream.insteadOf" https://github.com/nasa-jpl/L4YAML
reset_case() {
  rm -rf "$work/case"
  cp -a "$work/clean" "$work/case"
  vendor=$work/case/gate/vendor/l4yaml
}
rehash() {
  local path=$1 hash
  hash=$(git hash-object --no-filters "$vendor/$path")
  sed -i "s|^[0-9a-f]* $path$|$hash $path|" "$vendor/MANIFEST"
}
# Run shared host mutations against both implementations, on their own hosts.
expect() {
  local expected=$1 message=$2 status=0
  shift 2
  if "$offline"; then
    (cd "$work/case" && GIT_ALLOW_PROTOCOL=none "$root/.lake/build/bin/mitos-gate" vendor check) > "$work/out" 2>&1 || status=$?
  else
    "$work/case/.github/scripts/vendor-provenance.sh" "$@" > "$work/out" 2>&1 || status=$?
  fi
  [ "$status" -eq "$expected" ] || { cat "$work/out" >&2; fail "checker exited $status, wanted $expected"; }
  grep -Fq "$message" "$work/out" || { cat "$work/out" >&2; fail "checker did not name $message"; }
}
reset_case
if "$offline"; then
  expect 0 '21 modules'
else
  expect 0 '22 files equal upstream'
  reviewed "$vendor/MANIFEST" || fail 'review changed vendor manifest before updating the rules pin'
  sed -i '8i public import Std' "$vendor/L4YAML/Parser/Composition.lean"
  rehash L4YAML/Parser/Composition.lean
  if reviewed "$vendor/MANIFEST"; then fail 'a rehashed import passed the rules pin'; fi
fi
for path in L4YAML/Parser/Composition.lean LICENSE; do
  reset_case
  printf 'x' >> "$vendor/$path"
  expect 1 "$path"
  if ! "$offline"; then
    rehash "$path"
    if reviewed "$vendor/MANIFEST"; then fail "rehashed $path passed the rules pin"; fi
    expect 1 "$path"
  fi
done
reset_case
rm "$vendor/L4YAML/Parser/Fuel.lean"
expect 1 L4YAML/Parser/Fuel.lean
reset_case
printf 'extra\n' > "$vendor/extra"
expect 1 extra
reset_case
mkfifo "$vendor/fifo"
expect 1 fifo
reset_case
rm "$vendor/LICENSE"
ln -s /dev/null "$vendor/LICENSE"
expect 1 LICENSE
for name in PIN MANIFEST; do
  reset_case
  mv "$vendor/$name" "$work/$name"
  ln -s "$work/$name" "$vendor/$name"
  expect 1 "$name"
done
reset_case
chmod +x "$vendor/LICENSE"
expect 1 LICENSE
# Rehash to reach the parser, graph and startup inventory after the byte check.
if "$offline"; then
  reset_case
  sed -i '8i public meta import L4YAML.Missing' "$vendor/L4YAML/Parser/Composition.lean"
  rehash L4YAML/Parser/Composition.lean
  expect 1 L4YAML/Missing.lean
  reset_case
  sed -i '8i public meta import /- outer /- nested -/ -/ L4YAML.Parser.State -- extra edge' "$vendor/L4YAML/Parser/Composition.lean"
  rehash L4YAML/Parser/Composition.lean
  expect 0 '21 modules'
  reset_case
  sed -i '8i public import all L4YAML.Parser.State' "$vendor/L4YAML/Parser/Composition.lean"
  rehash L4YAML/Parser/Composition.lean
  expect 1 'unsupported import header'
  for module in Std Std.Data.HashMap.Raw Lean.Elab.Command; do
    reset_case
    sed -i "8i public import $module" "$vendor/L4YAML/Parser/Composition.lean"
    rehash L4YAML/Parser/Composition.lean
    expect 1 'unsupported import header'
  done
  for command in 'run_cmd IO.println "x"' '#eval 1' 'notation "extra" => True' 'infixl:60 "~extra~" => Nat.add' 'declare_syntax_cat extra' '/- prefix -/ initialize pure ()' 'builtin_initialize pure ()' 'macro_rules' 'elab_rules' '@[csimp] theorem extra : True := True.intro'; do
    reset_case
    printf '\n%s\n' "$command" >> "$vendor/L4YAML/Parser/Composition.lean"
    rehash L4YAML/Parser/Composition.lean
    expect 1 'startup inventory differs'
  done
  reset_case
  printf '\n@[\ncsimp] theorem extra : True := True.intro\n' >> "$vendor/L4YAML/Parser/Composition.lean"
  rehash L4YAML/Parser/Composition.lean
  expect 1 'startup inventory differs'
  reset_case
  sed -i 's/initialize capstoneAttr/initialize changedAttr/' "$vendor/L4YAML/CapstoneAttr.lean"
  rehash L4YAML/CapstoneAttr.lean
  expect 1 L4YAML/CapstoneAttr.lean
  for header in 'public meta' 'public import L4YAML.«Parser».State' 'public import L4YAML.Parser.State extra' 'prelude' 'public import'; do
    reset_case
    sed -i "8i $header" "$vendor/L4YAML/Parser/Composition.lean"
    rehash L4YAML/Parser/Composition.lean
    expect 1 'unsupported import header'
  done
  reset_case
  sed -i '8i /- missing terminator' "$vendor/L4YAML/Parser/Composition.lean"
  rehash L4YAML/Parser/Composition.lean
  expect 1 'unterminated header comment'
  reset_case
  sed -i '8i public import L4YAML.Parser.Composition' "$vendor/L4YAML/Parser/Composition.lean"
  rehash L4YAML/Parser/Composition.lean
  expect 1 'import closure differs'
  reset_case
  sed -i '/^public import L4YAML.Parser.TokenParser$/d' "$vendor/L4YAML/Parser/Composition.lean"
  rehash L4YAML/Parser/Composition.lean
  expect 1 'import closure differs'
fi
for name in lean-toolchain lakefile.toml lakefile.lean lake-manifest.json; do
  reset_case
  mkdir -p "$work/case/gate/vendor/other/nested"
  touch "$work/case/gate/vendor/other/nested/$name"
  expect 1 "$name"
done
for row in '0000000000000000000000000000000000000000 ../escape.lean' '0000000000000000000000000000000000000000 /absolute.lean'; do
  reset_case
  printf '%s\n' "$row" > "$vendor/MANIFEST"
  expect 1 'unsafe row'
done
reset_case
head -n 1 "$vendor/MANIFEST" >> "$vendor/MANIFEST"
expect 1 'unsorted or duplicates'
reset_case
printf '0000000000000000000000000000000000000000 ../escape.lean' >> "$vendor/MANIFEST"
expect 1 'unsafe row'
for branch in bad..name /leading trailing/; do
  reset_case
  sed -i "s|^branch=.*|branch=$branch|" "$vendor/PIN"
  expect 1 'invalid branch'
done
reset_case
sed -i 's/^toolchain=.*/toolchain=leanprover\/lean4:v4.36.0; touch SHOULD_NOT_EXIST/' "$vendor/PIN"
expect 1 'invalid fields'
[ ! -e "$work/case/SHOULD_NOT_EXIST" ] || fail 'PIN was executed'
reset_case
sed -i '1c url=$(touch SHOULD_NOT_EXIST)' "$vendor/PIN"
expect 1 'invalid fields'
[ ! -e "$work/case/SHOULD_NOT_EXIST" ] || fail 'PIN was executed'
if "$offline"; then
  echo 'vendor: offline mutations passed'
  exit 0
fi
reset_case
GIT_CONFIG_GLOBAL=/dev/null GIT_ALLOW_PROTOCOL=none expect 2 'cannot fetch'
TMPDIR="$work/missing" expect 2 'cannot create temporary directory'

printf 'leanprover/lean4:v4.32.0\n' > "$work/upstream/lean-toolchain"
git -C "$work/upstream" add lean-toolchain
git -C "$work/upstream" -c user.name=vendor-test -c user.email=vendor-test@invalid commit -qm toolchain
changed_rev=$(git -C "$work/upstream" rev-parse HEAD)
reset_case
sed -i "s/^rev=.*/rev=$changed_rev/" "$vendor/PIN"
expect 1 'upstream lean-toolchain differs'
sed -n 's/^toolchain=//p' "$root/gate/vendor/l4yaml/PIN" > "$work/upstream/lean-toolchain"
chmod +x "$work/upstream/LICENSE"
git -C "$work/upstream" add .
git -C "$work/upstream" -c user.name=vendor-test -c user.email=vendor-test@invalid commit -qm mode
changed_rev=$(git -C "$work/upstream" rev-parse HEAD)
reset_case
sed -i "s/^rev=.*/rev=$changed_rev/" "$vendor/PIN"
expect 1 LICENSE
git -C "$work/upstream" checkout -q --orphan unrelated "$rev"
git -C "$work/upstream" -c user.name=vendor-test -c user.email=vendor-test@invalid commit -qm unrelated
orphan_rev=$(git -C "$work/upstream" rev-parse HEAD)
git -C "$work/upstream" checkout -q "$pinned_branch"
reset_case
sed -i "s/^rev=.*/rev=$orphan_rev/" "$vendor/PIN"
expect 1 'not on upstream branch'
reset_case
expect 0 'equal upstream'
branch_tip=$(git -C "$work/upstream" rev-parse "$pinned_branch")
git -C "$work/upstream" update-ref "refs/heads/$pinned_branch" "$orphan_rev"
expect 1 'not on upstream branch'
git -C "$work/upstream" update-ref -d "refs/heads/$pinned_branch"
expect 2 'cannot fetch'
git -C "$work/upstream" update-ref "refs/heads/$pinned_branch" "$branch_tip"

reset_case
git -C "$work/case" init -q
git -C "$work/case" add .
git -C "$work/case" -c user.name=vendor-test -c user.email=vendor-test@invalid commit -qm base
base=$(git -C "$work/case" rev-parse HEAD)
touch "$work/case/unrelated"
git -C "$work/case" add unrelated
git -C "$work/case" -c user.name=vendor-test -c user.email=vendor-test@invalid commit -qm unrelated
head=$(git -C "$work/case" rev-parse HEAD)
EVENT_NAME=pull_request BASE_SHA=$base HEAD_SHA=$head GIT_ALLOW_PROTOCOL=none expect 0 'vendor unchanged' --if-changed
EVENT_NAME=push BEFORE_SHA=$base HEAD_SHA=$head GIT_ALLOW_PROTOCOL=none expect 0 'vendor unchanged' --if-changed
EVENT_NAME=push BEFORE_SHA=0000000000000000000000000000000000000000 HEAD_SHA=$head expect 0 'equal upstream' --if-changed
EVENT_NAME=push BEFORE_SHA= HEAD_SHA=$head GIT_ALLOW_PROTOCOL=none expect 2 'cannot fetch' --if-changed
EVENT_NAME=workflow_dispatch HEAD_SHA=$head GIT_ALLOW_PROTOCOL=none expect 0 'no change to compare' --if-changed
EVENT_NAME=workflow_dispatch HEAD_SHA=nothex expect 2 'invalid head' --if-changed
EVENT_NAME=schedule HEAD_SHA=$head expect 2 'invalid event' --if-changed
EVENT_NAME=pull_request BASE_SHA=$base HEAD_SHA=ffffffffffffffffffffffffffffffffffffffff expect 2 'Not a valid' --if-changed
printf 'x' >> "$vendor/LICENSE"
git -C "$work/case" add gate/vendor
git -C "$work/case" -c user.name=vendor-test -c user.email=vendor-test@invalid commit -qm tamper
changed=$(git -C "$work/case" rev-parse HEAD)
EVENT_NAME=pull_request BASE_SHA=$base HEAD_SHA=$changed expect 1 LICENSE --if-changed
EVENT_NAME=push BEFORE_SHA=$head HEAD_SHA=$changed expect 1 LICENSE --if-changed
EVENT_NAME=push BEFORE_SHA=0000000000000000000000000000000000000000 HEAD_SHA=$changed expect 1 LICENSE --if-changed
EVENT_NAME=pull_request BASE_SHA=$base HEAD_SHA=$head GIT_ALLOW_PROTOCOL=none expect 0 'vendor unchanged' --if-changed
printf 'vendor-provenance: reviewed bytes, upstream comparison and CI selection passed\n'
