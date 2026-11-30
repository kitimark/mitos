#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
error=$(mktemp)
trap 'rm -f "$error"' EXIT
status=0
.lake/build/bin/mitos-run 2>"$error" || status=$?
if [ "$status" -ne 1 ] || ! grep -Fxq "mitos-run is not implemented yet" "$error"; then
  cat "$error" >&2
  echo "FAIL mitos-run stub exited $status" >&2
  exit 1
fi
echo "ok   mitos-run scaffold"
