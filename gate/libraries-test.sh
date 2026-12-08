#!/usr/bin/env bash
set -u

root=$(cd "$(dirname "$0")/.." && pwd)
(cd "$root" && lake build mitos-gate >/dev/null) || { echo "FAIL lake build mitos-gate"; exit 1; }
bin="$root/.lake/build/bin/mitos-gate"
eval "$(cd "$root" && lake env bash -c 'printf "export LEAN_PATH=%q\nexport PATH=%q\n" "$LEAN_PATH" "$PATH"')"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

pass=0
fail=0

scratch() {
  local s=$tmp/root
  rm -rf "$s"
  mkdir -p "$s/core/Mitos" "$s/gate"
  cp "$root/lakefile.toml" "$root/lake-manifest.json" "$root/lean-toolchain" "$s/"
  ln -s "$root/.lake" "$s/.lake"
  cp "$root/core/lakefile.toml" "$root/core/lake-manifest.json" "$s/core/"
  ln -s "$root/core/.lake" "$s/core/.lake"
  cp "$root/core/Mitos/Library.lean" "$s/core/Mitos/"
  cp "$root/gate/LibraryPin.lean" "$root/gate/library-pin.txt" "$s/gate/"
}

run() {
  local mode=$1 got=0
  (cd "$tmp/root" && "$bin" libraries "$mode" >"$tmp/out" 2>&1) || got=$?
  echo "$got"
}

expect() {
  local name=$1 code=$2 got=$3; shift 3
  local ok=1 pat
  [ "$got" = "$code" ] || { echo "FAIL $name: exit $got, expected $code"; ok=0; }
  for pat in "$@"; do
    grep -F -q -- "$pat" "$tmp/out" || { echo "FAIL $name: output does not contain: $pat"; ok=0; }
  done
  if grep -F -q 'uncaught exception' "$tmp/out"; then echo "FAIL $name: uncaught exception"; ok=0; fi
  if [ "$ok" = 1 ]; then
    echo "ok   $name"
    pass=$((pass + 1))
  else
    sed 's/^/  | /' "$tmp/out"
    fail=$((fail + 1))
  fi
}

pin=$tmp/root/gate/library-pin.txt
calc='Lean.Elab.Tactic._aux_Mathlib_Tactic_Widget_Calc___elabRules_Lean_calcTactic_1'

scratch
expect "the committed pin, prelude and policy pass" 0 "$(run --check)" \
  "libraries: OK" "14 on toolchain kinds"

scratch
: >"$pin"
expect "--write writes the pin the clean process prints" 0 "$(run --write)" "wrote gate/library-pin.txt"
if cmp -s "$pin" "$root/gate/library-pin.txt"; then
  echo "ok   --write gives the committed pin again"
  pass=$((pass + 1))
else
  echo "FAIL --write gives another pin than the committed one"
  fail=$((fail + 1))
fi

scratch
sed -i 's/^lib-options \([0-9]*\)$/lib-options 1\1/' "$pin"
expect "a pin that is not what the packages give fails, with the command to run" 1 "$(run --check)" \
  "- lib-options 1" "run \`lake exe mitos-gate libraries --write\`" "libraries: 1 problem(s)"

scratch
printf 'hook toolchain tactic Lean.calcTactic Fake.elab Mathlib.Fake\n' >>"$pin"
expect "a library handler on a toolchain kind that hooks does not name fails" 1 "$(run --check)" \
  "unlisted library handler on a toolchain kind: hook toolchain tactic Lean.calcTactic Fake.elab Mathlib.Fake"

scratch
sed -i "/ $calc /d" "$pin"
expect "an entry of hooks that names no handler in the pin fails" 1 "$(run --check)" \
  "stale entry of hooks: $calc is no library handler on a toolchain kind"

scratch
sed -i 's/^base-kinds \([0-9]*\) .*/base-kinds \1 0/' "$pin"
expect "the gate's own syntax kinds must be the clean process's" 1 "$(run --check)" \
  "this process differs from the clean one: - base-kinds"

scratch
printf 'import Mathlib.Data.List.Dedup\n' >>"$tmp/root/core/Mitos/Library.lean"
expect "a prelude that is not the policy's import lines fails" 1 "$(run --check)" \
  "core/Mitos/Library.lean is not one import line for each of LibraryPolicy.preludeImports"

scratch
sed -i '1i import Mathlib.Basic.ExistsUnique' "$tmp/root/gate/LibraryPin.lean"
expect "the clean process refuses to load a library module itself" 1 "$(run --check)" \
  "gate/LibraryPin.lean imports " "it may load only the toolchain and library-free gate modules"

scratch
sed -i '1i import MitosGate.DecideList' "$tmp/root/gate/LibraryPin.lean"
expect "the clean process refuses a gate module that loads a library" 1 "$(run --check)" \
  "gate/LibraryPin.lean imports Batteries."

scratch
sed -i '1i import Mathlib.Tactic.Linter.DirectoryDependency' "$tmp/root/gate/LibraryPin.lean"
expect "the clean process names the library module it refuses" 1 "$(run --check)" \
  "gate/LibraryPin.lean imports Mathlib.Tactic.Linter.DirectoryDependency;"

scratch
sed -i 's/^  return 0$/  return 1/' "$tmp/root/gate/LibraryPin.lean"
expect "a clean process that fails fails the check, with its exit status" 1 "$(run --check)" \
  "the clean process exited with 1"

scratch
expect "libraries without --write or --check prints the usage" 2 "$(run --list)" \
  "mitos-gate libraries --write|--check"

echo "$pass passed, $fail failed"
[ "$fail" = 0 ]
