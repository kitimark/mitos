#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -IB test_land_local_git.py -v
exec python3 -IB test_land_worker.py -v
