#!/usr/bin/env bash
set -u

root=$(cd "$(dirname "$0")/.." && pwd)
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
cd "$root"
lake build mitos-gate >/dev/null || { echo "FAIL lake build mitos-gate"; exit 1; }
bin="$root/.lake/build/bin/mitos-gate"
tmp=$(mktemp -d)
cleanup_tool() {
  if [ -n "${tool_before:-}" ] && [ -f "$tool_before" ]; then
    local after="$tmp/tool-after"
    find "$tool_prefix" -print | sort >"$after"
    comm -13 "$tool_before" "$after" | awk '{ print length($0) "\t" $0 }' | sort -nr | cut -f2- |
      while IFS= read -r f; do
        rm -rf -- "$f"
      done
  fi
}
trap 'cleanup_tool; rm -rf "$tmp"' EXIT
out="$tmp/out"
sentinel="$tmp/init-sentinel"

export GIT_AUTHOR_NAME=lock-test
export GIT_AUTHOR_EMAIL=lock-test@example.com
export GIT_COMMITTER_NAME=lock-test
export GIT_COMMITTER_EMAIL=lock-test@example.com

pass=0
fail=0
ok() { echo "ok   $1"; pass=$((pass + 1)); }
bad() { echo "FAIL $1"; if [ -f "$out" ]; then sed 's/^/  | /' "$out"; fi; fail=$((fail + 1)); }

run_at() {
  local dir=$1
  shift
  lock_ec=0
  (
    cd "$dir" || exit 99
    eval "$(lake env bash -c 'printf "export LEAN_PATH=%q\nexport PATH=%q\n" "$LEAN_PATH" "$PATH"')"
    "$bin" "$@"
  ) >"$out" 2>&1 || lock_ec=$?
}

remote="$tmp/remote"
ws="$tmp/ws"
git init -q "$remote"
cp "$root/lean-toolchain" "$remote/lean-toolchain"
cat >"$remote/lakefile.toml" <<'EOF'
name = "toyext"
defaultTargets = ["ToyExt"]

[[lean_lib]]
name = "ToyExt"
globs = ["ToyExt", "ToyExt.+"]
EOF

# LockPackageReach covers edits to this package. The refusal and origin cases
# below still need the unmodified package and a writable local workspace.
mkdir -p "$remote/ToyExt"
cat >"$remote/ToyExt.lean" <<'EOF'
namespace ToyExt

def box (n : Nat) : Nat := n + 1

theorem box_ge (n : Nat) : box n ≥ n := by
  unfold box
  exact Nat.le_add_right n _

private def helper (n : Nat) : Nat := n + 2

def wrapped (n : Nat) : Nat := helper n

end ToyExt
EOF
cat >"$remote/ToyExt/Axiom.lean" <<'EOF'
namespace ToyExt.Axiom

axiom boom : Nat

end ToyExt.Axiom
EOF
cat >"$remote/ToyExt/Unsafe.lean" <<'EOF'
namespace ToyExt

unsafe def danger (n : Nat) : Nat := n

end ToyExt
EOF
cat >"$remote/ToyExt/Opaque.lean" <<'EOF'
namespace ToyExt.Opaque

private opaque hidden : Nat

def usesHidden : Nat := hidden

end ToyExt.Opaque
EOF
cat >"$remote/ToyExt/InitWrite.lean" <<EOF
initialize probe : Unit ← do
  IO.FS.writeFile "$sentinel" "ran"
EOF
git -C "$remote" add -A
git -C "$remote" -c commit.gpgsign=false commit -q -m "toy"
rev=$(git -C "$remote" rev-parse HEAD)

write_spec() {
  cat >"$ws/core/Mitos/Core/Spec.lean" <<EOF
import ToyExt
$1

namespace Mitos.Core.Spec

def used : Nat := ToyExt.box 0

def usedThm : ToyExt.box 0 ≥ 0 := ToyExt.box_ge 0

def usedWrap : Nat := ToyExt.wrapped 0
$2
end Mitos.Core.Spec
EOF
}

mkdir -p "$ws/core/Mitos/Core"
cp "$root/lean-toolchain" "$ws/lean-toolchain"
cp "$root/lean-toolchain" "$ws/core/lean-toolchain"
cat >"$ws/lakefile.toml" <<'EOF'
name = "toy-root"

[[require]]
name = "toy-core"
path = "core"
EOF
cat >"$ws/core/lakefile.toml" <<EOF
name = "toy-core"
packagesDir = "../.lake/packages"
defaultTargets = ["ToyCore"]

[[require]]
name = "toyext"
git = "file://$remote"
rev = "$rev"

[[lean_lib]]
name = "ToyCore"
globs = ["Mitos.Core.+"]
EOF
write_spec "" ""
if ! (cd "$ws/core" && lake update toyext >"$tmp/lake.out" 2>&1) \
    || ! (cd "$ws" && lake update >"$tmp/lake.out" 2>&1) \
    || ! (cd "$ws/core" && lake build >"$tmp/lake.out" 2>&1); then
  cat "$tmp/lake.out" >"$out"
  bad "could not prepare the toy workspace"
  exit 1
fi
run_at "$ws" lock
if [ "$lock_ec" != 0 ] || [ ! -f "$ws/statements.lock" ] || grep -q 'uncaught exception' "$out"; then
  bad "could not prepare the lock for the refusal cases"
  exit 1
fi

write_spec '' $'private opaque hiddenSpec : Nat := 0\nprivate inductive HiddenW : Type\n| mk : hiddenSpec = 0 → HiddenW\ndef usedHiddenW : Prop := Nonempty HiddenW\n'
if ! (cd "$ws/core" && lake build >"$tmp/lake.out" 2>&1); then
  cat "$tmp/lake.out" >"$out"
  bad "a reached unlisted spec opaque is refused"
else
  rm -f "$sentinel"
  run_at "$ws" lock --check
  if [ "$lock_ec" = 1 ] && grep -q 'opaque' "$out" && grep -q 'hiddenSpec' "$out" \
      && ! grep -q 'uncaught exception' "$out"; then
    ok "a reached unlisted spec opaque is refused"
  else
    bad "a reached unlisted spec opaque is refused"
  fi
fi

write_spec $'import ToyExt.Axiom\n' $'noncomputable def usedBoom : Nat := ToyExt.Axiom.boom\n'
if ! (cd "$ws/core" && lake build >"$tmp/lake.out" 2>&1); then
  cat "$tmp/lake.out" >"$out"
  bad "a reached toy axiom is refused"
else
  run_at "$ws" lock --check
  if [ "$lock_ec" = 1 ] && grep -q 'axiom' "$out" && grep -q 'boom' "$out" \
      && ! grep -q 'uncaught exception' "$out"; then
    ok "a reached toy axiom is refused"
  else
    bad "a reached toy axiom is refused"
  fi
fi

write_spec $'import ToyExt.Unsafe\n' $'unsafe def usedDanger : Nat := ToyExt.danger 0\n'
if ! (cd "$ws/core" && lake build >"$tmp/lake.out" 2>&1); then
  cat "$tmp/lake.out" >"$out"
  bad "a reached toy unsafe definition is refused"
else
  run_at "$ws" lock --check
  if [ "$lock_ec" = 1 ] && grep -q 'unsafe' "$out" && grep -q 'danger' "$out" \
      && ! grep -q 'uncaught exception' "$out"; then
    ok "a reached toy unsafe definition is refused"
  else
    bad "a reached toy unsafe definition is refused"
  fi
fi

write_spec $'import ToyExt.Opaque\n' $'def usedHidden : Nat := ToyExt.Opaque.usesHidden\n'
if ! (cd "$ws/core" && lake build >"$tmp/lake.out" 2>&1); then
  cat "$tmp/lake.out" >"$out"
  bad "a reached unlisted toy opaque is refused"
else
  run_at "$ws" lock --check
  if [ "$lock_ec" = 1 ] && grep -q 'opaque' "$out" && grep -q 'hidden' "$out" \
      && ! grep -q 'uncaught exception' "$out"; then
    ok "a reached unlisted toy opaque is refused"
  else
    bad "a reached unlisted toy opaque is refused"
  fi
fi

write_spec $'import ToyExt.InitWrite\n' ""
if ! (cd "$ws/core" && lake build >"$tmp/lake.out" 2>&1); then
  cat "$tmp/lake.out" >"$out"
  bad "a toy initialize that writes a file leaves no file after lock"
else
  rm -f "$sentinel"
  run_at "$ws" lock
  if [ "$lock_ec" = 0 ] && [ ! -e "$sentinel" ] && ! grep -q 'uncaught exception' "$out"; then
    ok "a toy initialize that writes a file leaves no file after lock"
  else
    echo "exit $lock_ec sentinel_exists=$([ -e "$sentinel" ] && echo yes || echo no)" >"$out"
    bad "a toy initialize that writes a file leaves no file after lock"
  fi
fi

mkdir -p "$ws/odd"
cat >"$ws/odd/lakefile.toml" <<'EOF'
name = "odd"
defaultTargets = ["Stray"]

[[lean_lib]]
name = "Stray"
EOF
cat >"$ws/odd/Stray.lean" <<'EOF'
def strayMarker : Nat := 1
EOF
cat >>"$ws/core/lakefile.toml" <<'EOF'

[[require]]
name = "odd"
path = "../odd"
EOF
write_spec $'import Stray\n' $'def usedStray : Nat := strayMarker\n'
if ! (cd "$ws/core" && lake update odd >"$tmp/lake.out" 2>&1) \
    || ! (cd "$ws" && lake update >"$tmp/lake.out" 2>&1) \
    || ! (cd "$ws/core" && lake build >"$tmp/lake.out" 2>&1); then
  cat "$tmp/lake.out" >"$out"
  bad "a module outside the toolchain, core, and packages is refused"
else
  run_at "$ws" lock --check
  if [ "$lock_ec" = 1 ] && grep -q 'Stray' "$out" && grep -q 'not the toolchain' "$out" \
      && ! grep -q 'uncaught exception' "$out"; then
    ok "a module outside the toolchain, core, and packages is refused"
  else
    bad "a module outside the toolchain, core, and packages is refused"
  fi
fi

badremote="$tmp/badremote"
badws="$tmp/badws"
git init -q "$badremote"
cp "$root/lean-toolchain" "$badremote/lean-toolchain"
mkdir -p "$badremote/Mitos/Core"
cat >"$badremote/lakefile.toml" <<'EOF'
name = "badname"
defaultTargets = ["BadName"]

[[lean_lib]]
name = "BadName"
globs = ["Mitos.Core.+"]
EOF
cat >"$badremote/Mitos/Core/X.lean" <<'EOF'
def planted : Nat := 1
EOF
cat >"$badremote/Mitos/Core/Spec.lean" <<'EOF'
import Mitos.Core.X

def usedPlant : Nat := planted
EOF
git -C "$badremote" add -A
git -C "$badremote" -c commit.gpgsign=false commit -q -m "plant Mitos.Core.X"
badrev=$(git -C "$badremote" rev-parse HEAD)
mkdir -p "$badws/core"
cp "$root/lean-toolchain" "$badws/lean-toolchain"
cp "$root/lean-toolchain" "$badws/core/lean-toolchain"
cat >"$badws/lakefile.toml" <<'EOF'
name = "toy-root"

[[require]]
name = "toy-core"
path = "core"
EOF
cat >"$badws/core/lakefile.toml" <<EOF
name = "toy-core"
packagesDir = "../.lake/packages"
defaultTargets = ["Dummy"]

[[require]]
name = "badname"
git = "file://$badremote"
rev = "$badrev"

[[lean_lib]]
name = "Dummy"
EOF
cat >"$badws/core/Dummy.lean" <<'EOF'
import Mitos.Core.Spec
EOF
bad_built=0
if (cd "$badws/core" && lake update badname >"$tmp/lake.out" 2>&1) \
    && (cd "$badws" && lake update >"$tmp/lake.out" 2>&1) \
    && (cd "$badws/core" && lake build >"$tmp/lake.out" 2>&1); then
  bad_built=1
fi
if [ "$bad_built" = 1 ]; then
  cp "$root/statements.lock" "$badws/statements.lock"
  run_at "$badws" lock --check
  if [ "$lock_ec" = 1 ] && grep -q 'Mitos.Core.X' "$out" && grep -q 'badname' "$out" \
      && ! grep -q 'uncaught exception' "$out"; then
    ok "a toy module named Mitos.Core.X is refused"
  else
    bad "a toy module named Mitos.Core.X is refused"
  fi
else
  cat "$tmp/lake.out" >"$out"
  bad "a toy module named Mitos.Core.X is refused"
fi

bdremote="$tmp/bdremote"
bdws="$tmp/bdws"
git init -q "$bdremote"
cp "$root/lean-toolchain" "$bdremote/lean-toolchain"
mkdir -p "$bdremote/Mitos/Core"
cat >"$bdremote/lakefile.toml" <<'EOF'
name = "builddir"
buildDir = "core/.lake/build"
defaultTargets = ["BadName"]

[[lean_lib]]
name = "BadName"
globs = ["Mitos.Core.+"]
EOF
cat >"$bdremote/Mitos/Core/X.lean" <<'EOF'
def planted : Nat := 1
EOF
cat >"$bdremote/Mitos/Core/Spec.lean" <<'EOF'
import Mitos.Core.X

def usedPlant : Nat := planted
EOF
git -C "$bdremote" add -A
git -C "$bdremote" -c commit.gpgsign=false commit -q -m "buildDir core"
bdrev=$(git -C "$bdremote" rev-parse HEAD)
mkdir -p "$bdws/core"
cp "$root/lean-toolchain" "$bdws/lean-toolchain"
cp "$root/lean-toolchain" "$bdws/core/lean-toolchain"
cat >"$bdws/lakefile.toml" <<'EOF'
name = "toy-root"

[[require]]
name = "toy-core"
path = "core"
EOF
cat >"$bdws/core/lakefile.toml" <<EOF
name = "toy-core"
packagesDir = "../.lake/packages"
defaultTargets = ["Dummy"]

[[require]]
name = "builddir"
git = "file://$bdremote"
rev = "$bdrev"

[[lean_lib]]
name = "Dummy"
EOF
cat >"$bdws/core/Dummy.lean" <<'EOF'
import Mitos.Core.Spec
EOF
bd_built=0
if (cd "$bdws/core" && lake update builddir >"$tmp/lake.out" 2>&1) \
   && (cd "$bdws" && lake update >"$tmp/lake.out" 2>&1) \
   && (cd "$bdws/core" && lake build >"$tmp/lake.out" 2>&1); then
  bd_built=1
fi
bd_olean=$(find "$bdws/.lake/packages/builddir" -path '*/core/.lake/build/lib/lean/Mitos/Core/X.olean' 2>/dev/null | head -1)
if [ "$bd_built" = 1 ] && [ -n "$bd_olean" ]; then
  cp "$root/statements.lock" "$bdws/statements.lock"
  run_at "$bdws" lock --check
  if [ "$lock_ec" = 1 ] && grep -q 'Mitos.Core.X' "$out" && grep -q 'builddir' "$out" \
      && ! grep -q 'uncaught exception' "$out"; then
    ok "a package buildDir under the package tree is refused for Mitos.Core"
  else
    bad "a package buildDir under the package tree is refused for Mitos.Core"
  fi
else
  cat "$tmp/lake.out" >"$out"
  echo "olean=$bd_olean" >>"$out"
  bad "a package buildDir under the package tree is refused for Mitos.Core"
fi

spoof_case() {
  local name=$1
  local builddir=$2
  local sremote="$tmp/spoof-remote-$name"
  local sws="$tmp/spoof-$name"
  spoof_built=0
  spoof_olean=""
  git init -q "$sremote"
  cp "$root/lean-toolchain" "$sremote/lean-toolchain"
  mkdir -p "$sremote/Mitos/Core"
  cat >"$sremote/lakefile.toml" <<EOF
name = "$name"
buildDir = "$builddir"
defaultTargets = ["BadName"]

[[lean_lib]]
name = "BadName"
roots = ["Mitos.Core.Plant"]
EOF
  cat >"$sremote/Mitos/Core/Plant.lean" <<'EOF'
def planted : Nat := 1
EOF
  git -C "$sremote" add -A
  git -C "$sremote" -c commit.gpgsign=false commit -q -m "spoof $name"
  local srev
  srev=$(git -C "$sremote" rev-parse HEAD)
  mkdir -p "$sws/core/Mitos/Core"
  cp "$root/lean-toolchain" "$sws/lean-toolchain"
  cp "$root/lean-toolchain" "$sws/core/lean-toolchain"
  cat >"$sws/lakefile.toml" <<'EOF'
name = "toy-root"

[[require]]
name = "toy-core"
path = "core"
EOF
  cat >"$sws/core/lakefile.toml" <<EOF
name = "toy-core"
packagesDir = "../.lake/packages"
defaultTargets = ["ToyCore"]

[[require]]
name = "$name"
git = "file://$sremote"
rev = "$srev"

[[lean_lib]]
name = "ToyCore"
roots = ["Mitos.Core.Spec"]
EOF
  cat >"$sws/core/Mitos/Core/Spec.lean" <<'EOF'
import Mitos.Core.Plant

namespace Mitos.Core.Spec

def usedPlant : Nat := planted

end Mitos.Core.Spec
EOF
  if (cd "$sws/core" && lake update "$name" >"$tmp/lake.out" 2>&1) \
      && (cd "$sws" && lake update >"$tmp/lake.out" 2>&1) \
      && (cd "$sws/core" && lake build >"$tmp/lake.out" 2>&1); then
    spoof_built=1
  fi
  spoof_olean=$(find "$sws" -path '*/Mitos/Core/Plant.olean' 2>/dev/null | head -1)
}

tool_prefix=$(cd "$root" && lean --print-prefix)
tool_before="$tmp/tool-before"
find "$tool_prefix" -print | sort >"$tool_before"
tws="$tmp/tws"
tpkg="$tws/toolspoof"
mkdir -p "$tpkg" "$tws/core/Mitos/Core"
tool_rel=$(realpath --relative-to="$tpkg" "$tool_prefix")
cat >"$tpkg/lakefile.toml" <<EOF
name = "toolspoof"
buildDir = "$tool_rel"
defaultTargets = ["ToolSpoof"]

[[lean_lib]]
name = "ToolSpoof"
EOF
cat >"$tpkg/ToolSpoof.lean" <<'EOF'
def toolMarker : Nat := 1
EOF
cp "$root/lean-toolchain" "$tws/lean-toolchain"
cp "$root/lean-toolchain" "$tws/core/lean-toolchain"
cat >"$tws/lakefile.toml" <<'EOF'
name = "toy-root"

[[require]]
name = "toy-core"
path = "core"
EOF
cat >"$tws/core/lakefile.toml" <<'EOF'
name = "toy-core"
packagesDir = "../.lake/packages"
defaultTargets = ["ToyCore"]

[[require]]
name = "toolspoof"
path = "../toolspoof"

[[lean_lib]]
name = "ToyCore"
globs = ["Mitos.Core.+"]
EOF
cat >"$tws/core/Mitos/Core/Spec.lean" <<'EOF'
import ToolSpoof

namespace Mitos.Core.Spec

def usedTool : Nat := toolMarker

end Mitos.Core.Spec
EOF
tool_built=0
if (cd "$tws/core" && lake update toolspoof >"$tmp/lake.out" 2>&1) \
    && (cd "$tws" && lake update >"$tmp/lake.out" 2>&1) \
    && (cd "$tws/core" && lake build >"$tmp/lake.out" 2>&1); then
  tool_built=1
fi
tool_olean="$tool_prefix/lib/lean/ToolSpoof.olean"
tool_trace="${tool_olean%.olean}.trace"
if [ "$tool_built" = 1 ] && { [ -f "$tool_olean.hash" ] || [ -f "$tool_trace" ]; }; then
  cp "$root/statements.lock" "$tws/statements.lock"
  run_at "$tws" lock --check
  if [ "$lock_ec" = 1 ] && grep -q 'ToolSpoof' "$out" && grep -q 'Lake .trace or .olean.hash' "$out" \
      && ! grep -q 'uncaught exception' "$out"; then
    ok "a package buildDir aimed at the toolchain is refused"
  else
    bad "a package buildDir aimed at the toolchain is refused"
  fi
else
  cat "$tmp/lake.out" >"$out"
  echo "olean_hash=$([ -f "$tool_olean.hash" ] && echo yes || echo no) trace=$([ -f "$tool_trace" ] && echo yes || echo no)" >>"$out"
  bad "a package buildDir aimed at the toolchain is refused"
fi
cleanup_tool

spoof_case outbuild "../../../core/.lake/build"
if [ "$spoof_built" = 1 ] && printf '%s\n' "$spoof_olean" | grep -q '/core/.lake/build/' \
    && ! printf '%s\n' "$spoof_olean" | grep -q '/.lake/packages/'; then
  cp "$root/statements.lock" "$tmp/spoof-outbuild/statements.lock"
  run_at "$tmp/spoof-outbuild" lock --check
  if [ "$lock_ec" = 1 ] && grep -q 'Mitos.Core.Plant' "$out" && grep -q 'does not exist' "$out" \
      && ! grep -q 'uncaught exception' "$out"; then
    ok "a package buildDir at core's build is refused"
  else
    bad "a package buildDir at core's build is refused"
  fi
else
  cat "$tmp/lake.out" >"$out"
  echo "olean=$spoof_olean built=$spoof_built" >>"$out"
  bad "a package buildDir at core's build is refused"
fi

spoof_case suffixbuild "../../../x/core/.lake/build"
if [ "$spoof_built" = 1 ] && printf '%s\n' "$spoof_olean" | grep -q '/x/core/.lake/build/'; then
  cp "$tmp/spoof-suffixbuild/core/.lake/build/lib/lean/Mitos/Core/Spec.olean" \
    "$(dirname "$spoof_olean")/Spec.olean"
  cp "$root/statements.lock" "$tmp/spoof-suffixbuild/statements.lock"
  run_at "$tmp/spoof-suffixbuild" lock --check
  if [ "$lock_ec" = 1 ] && grep -q 'Mitos.Core.Plant' "$out" && grep -q 'does not exist' "$out" \
      && ! grep -q 'uncaught exception' "$out"; then
    ok "a package buildDir whose path only ends like core's build is refused"
  else
    bad "a package buildDir whose path only ends like core's build is refused"
  fi
else
  cat "$tmp/lake.out" >"$out"
  echo "olean=$spoof_olean built=$spoof_built" >>"$out"
  bad "a package buildDir whose path only ends like core's build is refused"
fi

echo "$pass passed, $fail failed"
[ "$fail" = 0 ]
