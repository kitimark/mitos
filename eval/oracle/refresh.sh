#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
command -v go > /dev/null || { echo "refresh.sh: needs go" >&2; exit 2; }
export GOTOOLCHAIN=local GOWORK=off GOENV=off GOFLAGS='' GOPROXY=off CGO_ENABLED=0
want=go$(tr -d '[:space:]' < "$root/eval/diff/.go-version")
got=$(cd / && go env GOVERSION) || got=none
if [ "$got" != "$want" ]; then
  echo "refresh.sh: needs $want (eval/diff/.go-version); go env GOVERSION printed $got" >&2
  exit 2
fi
if [ "${1:-}" = --check ] && [ $# -eq 1 ]; then
  shopt -s nullglob
  set -- --check "$root"/examples/acme/Models/*/Corpus
  [ $# -gt 1 ] || { echo "refresh.sh: no corpus under examples/acme/Models/*/Corpus" >&2; exit 2; }
fi
export MITOS_ROOT="$root"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
(cd "$here" && go build -trimpath -o "$work/oracle" .) || { echo "refresh.sh: eval/oracle does not build" >&2; exit 2; }
"$work/oracle" "$@"
