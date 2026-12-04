#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
lake build mitos-gate
exec python3 -IB gate/test_land_view.py -v
