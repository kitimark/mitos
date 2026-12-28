#!/usr/bin/env bash
set -euo pipefail

if [ "$#" -gt 1 ]; then
  printf 'usage: no-tracked-lake.sh [repo]\n' >&2
  exit 2
fi

if [ "$#" -eq 1 ]; then
  repo=$1
else
  repo=$(cd "$(dirname "$0")/../.." && pwd)
fi

inside=$(git -C "$repo" rev-parse --is-inside-work-tree 2>/dev/null || true)
if [ "$inside" != true ]; then
  printf 'no-tracked-lake: %s is not a git work tree\n' "$repo" >&2
  exit 2
fi

list=$(mktemp)
trap 'rm -f "$list"' EXIT
git -C "$repo" ls-files -z >"$list"

bad=()
while IFS= read -r -d '' path; do
  case $path in
    .lake|.lake/*|*/.lake|*/.lake/*) bad+=("$path") ;;
  esac
done <"$list"

if [ "${#bad[@]}" -ne 0 ]; then
  printf 'tracked path with a .lake component:\n' >&2
  printf '%s\n' "${bad[@]}" >&2
  exit 1
fi

printf 'no tracked path has a .lake component\n'
