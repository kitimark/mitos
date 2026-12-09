#!/usr/bin/env bash
set -euo pipefail

fail() { printf 'author-sandbox.sh: %s\n' "$1" >&2; exit 2; }
usage='usage: gate/author-sandbox.sh [--scratch <dir>] accept --workspace <dir> [accept options...]'
(( EUID != 0 )) || fail 'run it as a normal user, not root'
CDPATH='' cd -P -- "$(dirname -- "$0")/.."
IFS= read -r -d '' repo < <(realpath -ze -- .)

scratch=
if [[ ${1:-} == --scratch ]]; then
  [[ -n ${2:-} ]] || fail "$usage"
  IFS= read -r -d '' scratch < <(realpath -ze -- "$2") || fail 'scratch directory does not exist'
  shift 2
fi
[[ ${1:-} == accept && ${2:-} == --workspace && -n ${3:-} ]] || fail "$usage"
IFS= read -r -d '' workspace < <(realpath -ze -- "$3") || fail 'workspace directory does not exist'
shift 3
for arg do
  [[ $arg != --workspace ]] || fail '--workspace is given twice'
done

lake build mitos-gate >&2
IFS= read -r -d '' prefix < <(lean --print-prefix && printf '\0') || fail 'could not read toolchain prefix'
[[ $prefix == *$'\n' ]] || fail 'expected a line from lean --print-prefix'
prefix=${prefix%$'\n'}
IFS= read -r -d '' toolchain < <(realpath -ze -- "$prefix")
if [[ -z $scratch ]]; then
  scratch=$(mktemp -d -- "${TMPDIR:-/tmp}/mitos-author.XXXXXXXX")
  IFS= read -r -d '' scratch < <(realpath -ze -- "$scratch")
fi
printf 'author-sandbox.sh: scratch %q\n' "$scratch" >&2

gate="$repo/.lake/build/bin/mitos-gate"
args_file=$(mktemp)
trap 'rm -f -- "$args_file"' EXIT
"$gate" sandbox argv author --repo "$repo" --toolchain "$toolchain" --workspace "$workspace" \
  --scratch "$scratch" -- "$gate" accept --workspace "$workspace" "$@" > "$args_file"
mapfile -d '' -t cmd < "$args_file"
rm -f -- "$args_file"
trap - EXIT
(( ${#cmd[@]} > 0 )) || fail 'the policy printer returned an empty command'
rc=0
{ "${cmd[@]}" </dev/null 2>&1 1>&3 3>&- | cat >&2; } 3>&1 | cat || rc=$?
if (( rc == 124 )); then
  echo "author-sandbox.sh: stopped at the author policy's time limit" >&2
fi
exit "$rc"
