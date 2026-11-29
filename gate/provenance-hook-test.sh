#!/usr/bin/env bash
set -eu

root=$(cd "$(dirname "$0")/.." && pwd)
(cd "$root" && lake build mitos-gate >/dev/null)
bash "$root/.claude/hooks/pr-state.test.sh" "$root/.lake/build/bin/mitos-gate"
