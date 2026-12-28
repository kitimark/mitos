#!/usr/bin/env bash
# Get Lean and build what the task needs. Run it once from the root, before anything else.
set -euo pipefail
cd "$(dirname "$0")"
start=$SECONDS
step() { echo "== $1, $((SECONDS - start)) s"; }
if ! command -v lake > /dev/null; then
  .github/scripts/install-elan.sh > /tmp/prepare-elan.log 2>&1
  ln -sf "$HOME"/.elan/bin/* /usr/local/bin/
fi
step "Lean is there"
mapfile -t libraries < <(grep -rhoE 'import (Mathlib|Cslib)[A-Za-z.]*' core/Mitos | awk '{print $2}' | sort -u | grep '^Mathlib')
# The cache of Mathlib asks for this file next to the lakefile.
echo core/lean-toolchain >> .git/info/exclude
cp lean-toolchain core/lean-toolchain
trap 'rm -f core/lean-toolchain' EXIT
(cd core && lake exe cache get "${libraries[@]}" && lake build) > /tmp/prepare-core.log 2>&1 || { tail -30 /tmp/prepare-core.log; exit 1; }
step "core is built"
(cd cli && lake build mitos) > /tmp/prepare-cli.log 2>&1 || { tail -30 /tmp/prepare-cli.log; exit 1; }
install -m 755 cli/.lake/build/bin/mitos /usr/local/bin/mitos
step "ready"
df -h . | tail -1
