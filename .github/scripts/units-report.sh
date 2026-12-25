#!/usr/bin/env bash
# The suites of `lake test` that a pull request's run skips, because main's ledger holds a pass with the same key, and
# a report of the CI units that it leaves unchanged (plan/ci-cache.md, Skipping). ci.yml runs main's copy of this script
# on main's files, and only reads the pull request's.
# Usage: units-report.sh <head>   on a checkout of the base commit; <head> holds the files that the run tests.
# It writes the job outputs `skip`, the suites, and `ledger`, the run that wrote the ledger. Any problem is a warning,
# and then there is no output, so every suite runs.
set -euo pipefail
shopt -s inherit_errexit
cd "$(dirname "$0")/../.."
# shellcheck source=.github/scripts/unit-runs.sh
. .github/scripts/unit-runs.sh
head=${1:?}
summary=${GITHUB_STEP_SUMMARY:-/dev/null}
mkdir -p "$work"

# The newest ledger of main, also when a later job of its run is still open or failed. An older one can hold a receipt
# that this one dropped, because the suite failed since. So when this one cannot be used, none is. Only a run that has
# written no ledger is passed over: one that was skipped or cancelled, or that is not there yet.
newest_ledger() {
  local found id commit end status
  found=$(runs unit-ledger.yml "$on_main and .conclusion != \"skipped\"" -f branch=main)
  while read -r id commit _; do
    [ -n "$id" ] || break
    end=$(jq -r --argjson id "$id" '.workflow_runs[] | select(.id == $id) | .conclusion // "open"' "$work/runs.json")
    gh api "repos/$repo/actions/runs/$id/artifacts?per_page=100" > "$work/artifacts.json"
    if [ "$end" = open ] || [ "$end" = cancelled ]; then
      if jq -e 'all(.artifacts[]; .name != "unit-ledger")' "$work/artifacts.json" > /dev/null; then continue; fi
    fi
    status=$(gh api "repos/$repo/compare/$commit...main" --jq .status)
    if [ "$status" = ahead ] || [ "$status" = identical ]; then
      fetch_ledger "$id" "$work/ledger" && echo "$id"
      return
    fi
    break
  done <<< "$found"
  echo "main has no ledger that can be used" >&2
  return 1
}

choose() {
  local id
  id=$(newest_ledger)
  timeout 60 "$gate" units skip "$work/ledger" "$(date +%s)" . "$head" > "$work/skip"
  if [ -s "$work/skip" ]; then
    { echo "$(wc -l < "$work/skip") suites do not run, because run $id wrote down a pass with the same key:"
      echo; sed 's/^/- /' "$work/skip"; echo; } | tee -a "$summary"
    printf 'skip=%s\nledger=%s\n' "$(paste -sd ' ' "$work/skip")" "$id" >> "${GITHUB_OUTPUT:-/dev/null}"
  else
    echo "No suite is skipped."
  fi
}

report() { timeout 60 "$gate" units report . "$head" > "$work/report.md" && tee -a "$summary" < "$work/report.md"; }

# Each in a process of its own, where a failure stops it: `set -e` is off in a function that `||` follows.
if [ $# -eq 2 ]; then "$2"; exit 0; fi
timeout 150 lake build --wfail mitos-gate || { echo "::warning::main's gate does not build in time, so every suite runs"; exit 0; }
"$0" "$head" choose || echo "::warning::the suites to skip are not known, so every suite runs"
"$0" "$head" report || echo "::warning::there is no report of the unchanged CI units"
