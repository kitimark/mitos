#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
exec python3 -IB .github/scripts/land-once/test_land.py -v
