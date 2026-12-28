#!/usr/bin/env bash
# Runs the tests of the agent hooks and scripts, all at once: every .claude/hooks/*.test.sh,
# .claude/scripts/*.test.sh and .agents/scripts/*.test.py that Git tracks, so a new test needs no
# line here. pstack.test.sh is a step of its own in ci-lane.sh. It prints the log of a test that
# fails, and fails when one does or when a folder has no test.
#
# Usage: agent-tests.sh [<root>]
set -euo pipefail
cd "${1:-$(dirname "$0")/../..}"

logs=$(mktemp -d)
trap 'rm -rf "$logs"' EXIT
tests=() pids=() status=0
for pattern in '.claude/hooks/*.test.sh' '.claude/scripts/*.test.sh' '.agents/scripts/*.test.py'; do
  mapfile -d '' found < <(git ls-files -z -- "$pattern")
  [ "${#found[@]}" -gt 0 ] || { echo "::error::Git lists no test for $pattern"; status=1; }
  tests+=("${found[@]}")
done
for i in "${!tests[@]}"; do
  case ${tests[i]} in
    .claude/scripts/pstack.test.sh) unset 'tests[i]'; continue ;;
    *.py) python3 "${tests[i]}" >"$logs/$i" 2>&1 & ;;
    *) bash "${tests[i]}" >"$logs/$i" 2>&1 & ;;
  esac
  pids[i]=$!
done
for i in "${!tests[@]}"; do
  if wait "${pids[i]}"; then
    echo "ok   ${tests[i]}"
  else
    status=1
    echo "::error::${tests[i]} failed. Its log:"
    sed 's/^/    | /' "$logs/$i"
  fi
done
exit "$status"
