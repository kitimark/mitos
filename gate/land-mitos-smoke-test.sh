#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
exec python3 -IB labs/land-smoke/test_preflight.py -v
