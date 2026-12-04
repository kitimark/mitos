#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
exec python3 -IB -m unittest discover -s . -p 'test_land_github_*.py' -v
