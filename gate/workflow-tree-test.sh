#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
lake build mitos-gate >/dev/null
python3 gate/workflow-tree-check.py "$root/.lake/build/bin/mitos-gate"
