#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)

for path in .github/workflows/land.{yml,yaml} \
  .github/scripts/land-{decide,apply,report,recheck-ordinary,digest}.sh \
  .claude/scripts/lib/land-snapshot.sh \
  .claude/scripts/land.sh .claude/scripts/land-queue.py; do
  if [ -e "$root/$path" ] || [ -L "$root/$path" ]; then
    echo "retired Land entry point exists: $path" >&2; exit 1
  fi
done
printf '%s\n' 'No retired Land entry point exists.'
