#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

usage() { echo "usage: accept-plugins.sh --list | --lint-only | --record|--no-record [<plugin>]" >&2; exit 2; }
mode=${1:-}
case $mode in
  --list|--lint-only) [ "$#" -eq 1 ] || usage ;;
  --record|--no-record)
    [ "$#" -le 2 ] || usage
    [ "$#" -lt 2 ] || [ -n "$2" ] || usage
    ;;
  *) usage ;;
esac
only=${2:-}
cd "$(dirname "$0")/../.."
ws=examples/acme
fail() { echo "::error::accept-plugins.sh: $*" >&2; exit 1; }
names() { sort | tr '\n' ' '; }

[ -d "$ws/accepted" ] || fail "accepted/ holds no record to accept"
[ ! -L "$ws/accepted" ] || fail "accepted/ must be a directory in the workspace, not a symbolic link"
stray=$(find "$ws/accepted" -mindepth 1 \( ! -type f -o ! -regex '.*/[A-Za-z][A-Za-z0-9_]*\.json' \) -print)
[ -z "$stray" ] || fail "accepted/ holds something that is not a record: $stray"
shopt -s nullglob
records=("$ws"/accepted/*.json)
[ "${#records[@]}" -gt 0 ] || fail "accepted/ holds no record to accept"
stray=$(find "$ws/Plugins" -mindepth 1 \( ! -type f -o -path "$ws/Plugins/*/*" -o ! -regex '.*/[A-Za-z][A-Za-z0-9_]*\.lean' \) -print)
[ -z "$stray" ] || fail "Plugins/ holds a nonregular Lean entry, subdirectory or invalid plugin name: $stray"
plugins=$(find "$ws/Plugins" -maxdepth 1 -type f -name '*.lean' -printf '%f\n' | sed 's/\.lean$//' | names)
recorded=$(printf '%s\n' "${records[@]##*/}" | sed 's/\.json$//' | names)
[ "$plugins" = "$recorded" ] || fail "Plugins/ holds [$plugins] and accepted/ holds records for [$recorded]"

plugins_to_accept=()
models_to_accept=()
for record in "${records[@]}"; do
  plugin=${record##*/}
  plugin=${plugin%.json}
  jq -e --arg name "$plugin" '.plugin == $name' "$record" >/dev/null 2>&1 \
    || fail "$record does not name the plugin $plugin"
  model=$(jq -er --arg expected "Models.$plugin.model" '.model | select(. == $expected)' "$record") \
    || fail "$record does not name the model Models.$plugin.model, the one plugin $plugin is judged against"
  jq -se 'length == 1' "$record" >/dev/null || fail "$record is not one JSON document"
  if [ -z "$only" ] || [ "$only" = "$plugin" ]; then
    plugins_to_accept+=("$plugin")
    models_to_accept+=("$model")
  fi
done
[ "${#plugins_to_accept[@]}" -gt 0 ] || fail "accepted/ holds no record for $only"

if [ "$mode" = --list ]; then
  jq -cn --args '$ARGS.positional' "${plugins_to_accept[@]}"
  exit 0
fi

for i in "${!plugins_to_accept[@]}"; do
  args=(accept --workspace "$ws" --plugin "${plugins_to_accept[i]}" --model "${models_to_accept[i]}" --paranoid)
  case $mode in
    --record|--lint-only) args+=("$mode") ;;
  esac
  lake exe mitos-gate "${args[@]}"
done

if [ "$mode" = --record ]; then
  git diff --exit-code -- "$ws/accepted" \
    || fail "a committed record is not what accept --record writes for this tree; re-record it at the head, after the last rebase"
  left=$(git status --porcelain --untracked-files=all -- "$ws/accepted")
  [ -z "$left" ] || fail "the gate left files that are not committed: $left"
fi
