#!/usr/bin/env bash
# Start ci.yml on main, wait for that one run, and exit 0 only when it succeeded.
set -euo pipefail

repo=${GITHUB_REPOSITORY:?}
[[ $repo =~ ^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ ]] || exit 2
poll=${POLL_SECONDS:-60}
summary=${GITHUB_STEP_SUMMARY:-/dev/null}

# The answer names the run, so no other run on main can be taken for it.
id=$(gh api -X POST "repos/$repo/actions/workflows/ci.yml/dispatches" \
  -f ref=main -F return_run_details=true --jq .workflow_run_id) || id=
[[ $id =~ ^[0-9]+$ ]] || { echo "::error::the dispatch of ci.yml on main named no run"; exit 1; }
url="https://github.com/$repo/actions/runs/$id"
echo "Waiting for $url"

failures=0
while :; do
  sleep "$poll"
  if state=$(gh api "repos/$repo/actions/runs/$id" --jq '"\(.status) \(.conclusion)"'); then
    failures=0
  else
    failures=$((failures + 1))
    [ "$failures" -lt 5 ] || { echo "::error::cannot read $url: five reads in a row failed"; exit 1; }
    continue
  fi
  [ "${state%% *}" = completed ] || continue
  conclusion=${state#* }
  printf '### ci on main: %s\n%s\n' "$conclusion" "$url" >> "$summary"
  [ "$conclusion" = success ] || { echo "::error::ci on main ended $conclusion: $url"; exit 1; }
  echo "ci on main ended success"
  exit 0
done
