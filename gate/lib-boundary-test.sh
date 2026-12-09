#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
check=$root/gate/lib-boundary-check.py
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
tree=$work/tree

fail() { printf 'FAIL %s\n' "$*" >&2; exit 1; }
fresh() {
  rm -rf "$tree"
  mkdir -p "$tree/gate"
  cp "$root/lakefile.toml" "$tree/lakefile.toml"
  cp -a "$root/gate/MitosGate" "$tree/gate/MitosGate"
}
expect() {
  local want=$1 name=$2 status=0
  python3 -I "$check" "$tree" > "$work/out" 2>&1 || status=$?
  if [ "$want" = ok ]; then
    [ "$status" -eq 0 ] || { cat "$work/out" >&2; fail "$name: exit $status, expected 0"; }
  else
    { [ "$status" -eq 1 ] && grep -Fq -- "$want" "$work/out"; } || { cat "$work/out" >&2; fail "$name: exit $status, expected 1 and '$want'"; }
  fi
  printf 'ok   %s\n' "$name"
}
# Remove the lakefile line that lists "$1", and append it to the roots list that follows the line "$2".
move_root() {
  python3 -I - "$tree/lakefile.toml" "$1" "$2" <<'PY'
import sys
path, mod, lib = sys.argv[1:]
lines = open(path).read().split("\n")
entry = f'  "{mod}",'
assert entry in lines, mod
lines.remove(entry)
at = lines.index(f'name = "{lib}"')
lines.insert(lines.index("roots = [", at) + 1, entry)
open(path, "w").write("\n".join(lines))
PY
}

fresh
expect ok 'L1 the repository'
module=$(grep -l '^module$' "$root"/gate/MitosGate/*.lean | head -1)
plain=$(grep -L '^module$' "$root"/gate/MitosGate/*.lean | head -1)
module=MitosGate.$(basename "$module" .lean)
plain=MitosGate.$(basename "$plain" .lean)

fresh
move_root "$module" MitosGateNonModule
expect "lists $module in MitosGateNonModule, not in MitosGate" 'L2 a module in the non-module library'
fresh
move_root "$plain" MitosGate
expect "lists $plain in MitosGate, not in MitosGateNonModule" 'L3 a non-module in the module library'
fresh
sed -i "/^  \"$plain\",\$/d" "$tree/lakefile.toml"
expect "lists $plain in no library; list it in MitosGateNonModule" 'L4 a non-module in no library'
fresh
sed -i "/^  \"$module\",\$/d" "$tree/lakefile.toml"
expect "lists $module in no library; list it in MitosGate" 'L5 a module in no library'
fresh
sed -i "0,/^  \"$module\",\$/s//  \"$module\",\n  \"$module\",/" "$tree/lakefile.toml"
expect "lists $module twice" 'L6 a root listed twice'
fresh
sed -i "0,/^  \"$plain\",\$/s//  \"$plain\",\n  \"$module\",/" "$tree/lakefile.toml"
expect "is a root of both MitosGate and MitosGateNonModule" 'L7 a root in both libraries'
fresh
sed -i "0,/^  \"$plain\",\$/s//  \"$plain\",\n  \"MitosGate.NoSuchFile\",/" "$tree/lakefile.toml"
expect 'MitosGate.NoSuchFile, which has no file' 'L8 a root with no file'
fresh
printf 'public import Lean\n' > "$tree/gate/MitosGate/Extra.lean"
expect 'MitosGate/Extra.lean: not a module' 'L9 a new non-module file nobody listed'
fresh
printf 'module\n\npublic import Lean\n' > "$tree/gate/MitosGate/Extra.lean"
sed -i "0,/^  \"$module\",\$/s//  \"$module\",\n  \"MitosGate.Extra\",/" "$tree/lakefile.toml"
expect ok 'L10 a new module file listed in MitosGate'
fresh
printf '/-! a doc -/\n-- a comment\nmodule\n\npublic import Lean\n' > "$tree/gate/MitosGate/Extra.lean"
expect 'MitosGate/Extra.lean: a module (it starts with module), but lakefile.toml lists MitosGate.Extra in no library' 'L11 a module after comments counts as a module'
fresh
printf 'modules_of_lean\n' > "$tree/gate/MitosGate/Extra.lean"
expect 'MitosGate/Extra.lean: not a module' 'L12 a first word that only starts with module'
fresh
printf '/- module -/\nimport Lean\n' > "$tree/gate/MitosGate/Extra.lean"
expect 'MitosGate/Extra.lean: not a module' 'L13 module inside a comment'
fresh
sed -i 's/^name = "MitosGateNonModule"/name = "MitosGateElsewhere"/' "$tree/lakefile.toml"
expect 'no lean_lib MitosGateNonModule' 'L14 the non-module library is gone'
fresh
python3 -I - "$tree/lakefile.toml" <<'PY'
import sys
p = sys.argv[1]
s = open(p).read()
at = s.index('name = "MitosGateNonModule"')
s = s[:at] + s[at:].replace('srcDir = "gate"', 'srcDir = "gate-test"', 1)
open(p, "w").write(s)
PY
expect "the lean_lib MitosGateNonModule has srcDir 'gate-test'" 'L15 another source directory'
fresh
python3 -I - "$tree/lakefile.toml" <<'PY'
import sys
p = sys.argv[1]
s = open(p).read()
at = s.index('name = "MitosGate"')
s = s[:at] + s[at:].replace('srcDir = "gate"', 'srcDir = "gate"\nglobs = ["MitosGate.+"]', 1)
open(p, "w").write(s)
PY
expect 'the lean_lib MitosGate sets globs' 'L16 globs'
echo 'lib-boundary: done'
