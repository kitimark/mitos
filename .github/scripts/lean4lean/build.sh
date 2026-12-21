#!/usr/bin/env bash
# Builds the lean4lean that `mitos-gate accept --paranoid` runs (gate/MitosGate/Accept.lean,
# paranoidKernels) in place of the toolchain's copy, at .lake/kernels/lean4lean.
#
# The source is the lean4lean that Lean v4.37.1 bundles: Kha/lean4lean at tag lean4-bundle-4.35,
# the commit below, as lean4's src/CMakeLists.txt pins it, built with that checkout's own
# lean-toolchain as lean4's release CI builds it. replay-strings.patch adds the Replay fix of
# digama0/lean4lean#69. Without it, lean4lean rejects valid exports with
# `unknown constant 'Char.ofNat'`, depending only on the names of the declarations: GoEnv's adequacy
# export is one (#1343).
#
# .lake/kernels/lean4lean.inputs holds the sha256 of this script and the patch, so a rerun with the
# same inputs does nothing. Usage: .github/scripts/lean4lean/build.sh
set -euo pipefail
cd "$(dirname "$0")/../../.."
export PATH="$HOME/.elan/bin:$PATH"

here=.github/scripts/lean4lean
repo=https://github.com/Kha/lean4lean
rev=456abe5015fc8f54ea595561fc39523d7733c93f
toolchain=leanprover/lean4-nightly:nightly-2026-09-06
out=.lake/kernels
attempts=5
delay="${INSTALL_RETRY_DELAY:-10}"

inputs=$(cat "$here/build.sh" "$here/replay-strings.patch" | sha256sum | cut -d' ' -f1)
if [ -x "$out/lean4lean" ] && [ "$(cat "$out/lean4lean.inputs" 2>/dev/null)" = "$inputs" ]; then
  echo "$out/lean4lean is built from these inputs: nothing to do."
  exit 0
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
src="$work/lean4lean"
git init -q "$src"
n=1
until git -C "$src" fetch -q --depth 1 "$repo" "$rev"; do
  if [ "$n" -ge "$attempts" ]; then
    echo "::error::fetching $rev from $repo failed after $attempts attempts"
    exit 1
  fi
  echo "fetch failed (attempt $n of $attempts); retrying in $((delay * n))s."
  sleep $((delay * n))
  n=$((n + 1))
done
git -C "$src" -c advice.detachedHead=false checkout -q FETCH_HEAD
[ "$(git -C "$src" rev-parse HEAD)" = "$rev" ] || { echo "::error::$repo did not serve $rev"; exit 1; }
[ "$(cat "$src/lean-toolchain")" = "$toolchain" ] ||
  { echo "::error::$rev pins $(cat "$src/lean-toolchain"), not $toolchain"; exit 1; }
git -C "$src" apply "$PWD/$here/replay-strings.patch"

n=1
until elan toolchain install "$toolchain"; do
  if [ "$n" -ge "$attempts" ]; then
    echo "::error::elan toolchain install $toolchain failed after $attempts attempts"
    exit 1
  fi
  echo "elan toolchain install $toolchain failed (attempt $n of $attempts); retrying in $((delay * n))s."
  sleep $((delay * n))
  n=$((n + 1))
done
(cd "$src" && lake build lean4lean)

mkdir -p "$out"
rm -f "$out/lean4lean.inputs"
install -m 755 "$src/.lake/build/bin/lean4lean" "$out/lean4lean.new"
mv -f "$out/lean4lean.new" "$out/lean4lean"
printf '%s\n' "$inputs" > "$out/lean4lean.inputs"
echo "Built $out/lean4lean."
