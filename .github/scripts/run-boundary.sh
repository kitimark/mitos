#!/usr/bin/env bash
# The glue around mitos-gate run-boundary (gate/MitosGate/RunBoundary.lean), which holds the checks:
# lock the tree, refuse a hold folder an earlier run left, run the static checks, then build run/
# with examples/ moved aside and check the build. Suite.RunBoundary (lake test) holds the cases.
set -euo pipefail

[ $# -le 1 ] || { echo "usage: run-boundary.sh [<root>]" >&2; exit 2; }
gate=$(cd "$(dirname "$0")/../.." && pwd)/.lake/build/bin/mitos-gate
root=$(cd "${1:-$(dirname "$0")/../..}" && pwd)
cd "$root"
fail() { echo "::error::run-boundary.sh: $*" >&2; exit 1; }

[ -x "$gate" ] || fail "no gate binary at $gate; build it with lake build mitos-gate"
mkdir -p .lake
exec {lock_fd}<.lake
flock -n "$lock_fd" || fail "another run-boundary.sh is checking this project"
left=$(find .lake -maxdepth 1 -name 'run-boundary.*' -print)
[ -z "$left" ] || fail "an earlier run left examples/ moved aside in $(printf '%q' "$left"); move it back, then run again"
"$gate" run-boundary

hold=$(mktemp -d "$root/.lake/run-boundary.XXXXXX")
restore() {
  trap - EXIT
  if [ -d "$hold/examples" ]; then
    if [ -e "$root/examples" ] || [ -L "$root/examples" ]; then
      fail "the build made a new examples/ while the real one was moved aside; the real one stays in $hold"
    fi
    mv -T "$hold/examples" "$root/examples" || fail "could not restore examples/ from $hold"
  fi
  rm -rf "$hold"
}
trap restore EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
rm -rf run/.lake
cp run/lake-manifest.json "$hold/lake-manifest.json"
mv -T examples "$hold/examples"
status=0
lake --dir run build --wfail || status=$?
[ "$status" -eq 0 ] || fail "run/ does not build with examples/ moved aside (exit $status)"
cmp -s "$hold/lake-manifest.json" run/lake-manifest.json \
  || fail "the build changed run/lake-manifest.json, so run/lakefile.toml requires more than the manifest lists"
"$gate" run-boundary --built
restore
echo "ok   run/ requires only core, it builds with examples/ moved aside, and each executable root has a public main"
