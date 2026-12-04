#!/usr/bin/env bash
set -u

if [ "${1:-}" = queue ]; then
  shift
  exec python3 -I "$(dirname -- "${BASH_SOURCE[0]}")/land-queue.py" "$@"
fi

printf 'usage: land.sh queue [--limit N]\n' >&2
exit 2
