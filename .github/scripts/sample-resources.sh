#!/usr/bin/env bash
# Diagnostics only. No -e, and exit 0 at the end: a broken tool here must not turn the nightly red.
set -uo pipefail

usage='usage: sample-resources.sh before|during|after'

resource_line() {
  free -m | awk '/^Mem:/ {printf "mem used %sM, available %sM", $3, $7} /^Swap:/ {printf ", swap used %sM", $3}'
  df -h --output=avail / | awk 'NR == 2 {printf ", disk free %s", $1}'
  ps -eo rss=,comm= --sort=-rss | awk 'NR <= 3 {printf ", %s %dM", $2, $1 / 1024}'
  awk '$1 == "oom_kill" {printf ", oom kills %s", $2}' /proc/vmstat
}

[ $# -eq 1 ] || { echo "$usage" >&2; exit 2; }
case $1 in
  before)
    nproc
    free -m
    swapon --show
    df -h
    ;;
  during)
    # Wait 10 s on a pipe that nothing writes to: a `sleep` would outlive the kill that ends this loop.
    exec 3<> <(:)
    while :; do echo "resources $(date -u +%T): $(resource_line)"; read -r -t 10 -u 3; done
    ;;
  after)
    free -m
    df -h
    sudo -n dmesg | grep -i -E '(^|[^a-z])oom|out of memory' | tail -n 20
    ;;
  *)
    echo "$usage" >&2
    exit 2
    ;;
esac
exit 0
