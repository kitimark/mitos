#!/usr/bin/env bash
# Run both steps from the root of a disposable checkout (nightly uses a fresh runner).
# Only setup and the subsequent checks use the candidate. No Lake build to plan the bump.
set -euo pipefail
export LC_ALL=C
scripts=$(cd "$(dirname "$0")" && pwd)
[[ $# == 1 ]] || { echo 'usage: bump-lean.sh <version> | --lock' >&2; exit 1; }
[[ -f core/lakefile.toml && ! -L core && ! -L .lake ]] ||
  { echo 'expected a disposable Mitos checkout root' >&2; exit 1; }

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
"$scripts/install-toolchains.sh" --list >"$scratch/paths"
mapfile -d '' -t paths <"$scratch/paths"
[[ " ${paths[*]} " == *' lean-toolchain '* ]] || { echo 'missing lean-toolchain' >&2; exit 1; }

# Setup may restore .lake between invocations. Bind the subsequent check to
# the original plan and compiler, including across separate Actions steps.
plan=.lake/mitos-upgrade.json
seal=.lake/mitos-upgrade.sha256
if [[ $1 == --lock ]]; then
  [[ -f $plan && ! -L $plan && -f $seal && ! -L $seal ]]
  read -r trusted digest <"$seal"
  [[ $digest == "$(sha256sum <"$plan" | cut -d' ' -f1)" &&
      "${MITOS_UPGRADE_SEAL:-$trusted $digest}" == "$trusted $digest" ]] ||
    { echo 'upgrade plan changed after preparation' >&2; exit 1; }
else
  [[ ! -e $plan && ! -L $plan && ! -e $seal && ! -L $seal ]] ||
    { echo 'expected a fresh upgrade checkout' >&2; exit 1; }
  trusted=$(cat "$scripts/../../lean-toolchain")
fi
if [[ -e .git ]]; then
  if [[ $1 != --lock ]]; then
    git diff --exit-code HEAD --
  fi
  git ls-files -z -- '*lakefile.toml' '*lean-toolchain' '*lake-manifest.json' >"$scratch/tracked"
fi
[[ $trusted =~ ^leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+(-rc[0-9]+)?$ ]] ||
  { echo 'invalid trusted toolchain' >&2; exit 1; }

if ! command -v lean >/dev/null; then
  "$scripts/install-elan.sh"
  export PATH="$HOME/.elan/bin:$PATH"
  "$scripts/install-toolchains.sh"
fi
# Like the lane selector, run the reviewed gate module directly on the pinned
# toolchain. Lake.Toml's native primitives come from that same distribution.
cp "$scripts/../../gate/MitosGate/Upgrade.lean" "$scratch/Upgrade.lean"
echo 'def main := MitosGate.Upgrade.cli' >>"$scratch/Upgrade.lean"
prefix=$(ELAN_TOOLCHAIN=$trusted lean --print-prefix)
ELAN_TOOLCHAIN=$trusted "$prefix/bin/lean" -DwarningAsError=true --load-dynlib="$prefix/lib/lean/libLake_shared.so" \
  --run "$scratch/Upgrade.lean" "$1" "$scratch/tracked" "${paths[@]}"
if [[ $1 != --lock ]]; then
  digest=$(sha256sum <"$plan" | cut -d' ' -f1)
  (set -C; printf '%s %s\n' "$trusted" "$digest" >"$seal")
  if [[ -n ${GITHUB_ENV:-} ]]; then
    printf 'MITOS_UPGRADE_SEAL=%s %s\n' "$trusted" "$digest" >>"$GITHUB_ENV"
  fi
fi
