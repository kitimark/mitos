#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build mitos-gate >/dev/null
exec python3 -I .github/scripts/record-fixtures.py
