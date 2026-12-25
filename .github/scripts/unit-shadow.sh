#!/usr/bin/env bash
# What a cache of every unit would skip in each run of CI, by main's ledger (plan/ci-cache.md, Shadow mode). A report.
# Usage: unit-shadow.sh   on a full checkout of main, with the gate built and the ledger's artifact in
#                         $RUNNER_TEMP/ledger: `old`, the ledger before the update, and `since`, when its run began.
#                         It writes $RUNNER_TEMP/ledger/shadow, a line for each attempt of a run that ended since then.
set -euo pipefail
shopt -s inherit_errexit
cd "$(dirname "$0")/../.."
self=$PWD/.github/scripts/unit-shadow.sh
# shellcheck source=.github/scripts/unit-runs.sh
. .github/scripts/unit-runs.sh

# one <kind> <run id> <attempt> [<commit>]: one attempt, in a process of its own. A pull request chooses its files
# and the names of its jobs, so what it makes fail or grow has to stop only the reading of its own run.
one() {
  local kind=$1 id=$2 attempt=$3 commit=${4:-} used
  # A path of its own, because a killed `git worktree add` leaves its path locked.
  local tree=$work/tree-$id-$attempt
  # If memory runs out, the kernel stops this process first, and the job goes on.
  echo 1000 > /proc/self/oom_score_adj
  export GIT_LFS_SKIP_SMUDGE=1
  jobs "actions/runs/$id/attempts/$attempt"
  record "actions/runs/$id/attempts/$attempt" "$work/one.run"
  # A run in which no lane started shows nothing.
  jq -e 'any(.jobs[]; (.name | test("^(lane \\(|full$)")) and .conclusion != "skipped")' "$work/jobs.json" > /dev/null || return 0
  if [ -z "$commit" ]; then commit=$(tested_commit); fi
  if [ -z "$commit" ]; then echo "it names no commit that it tested"; return 1; fi
  git cat-file -e "$commit^{commit}" 2> /dev/null || git fetch --quiet origin "$commit"
  git worktree add --quiet --detach "$tree" "$commit"
  # A run from before CI skipped anything names no ledger.
  used=$(used_ledger)
  used=$(skipped_by "${used:-none}")
  "$gate" units shadow "$work/old" "$work/line" "$work/one.run" "$tree" "$used"
  printf '%s\t%s\t%s\n' "$kind" "$attempt" "$(cat "$work/line")" >> "$work/shadow"
}
if [ "${1:-}" = one ]; then shift; one "$@"; exit 0; fi
[ $# -eq 0 ] || { echo "usage: unit-shadow.sh" >&2; exit 2; }

if ! [ -f "$work/old" ] || ! [ -f "$work/since" ]; then echo "There was no old ledger, so no run is compared."; exit 0; fi
since=$(cat "$work/since")
main=$(git rev-parse HEAD)
: > "$work/shadow"
: > "$work/missed"
limit=${SHADOW_LIMIT:-60} budget=${SHADOW_BUDGET:-900}

# all <kind> <run id> [<commit>]: each attempt, because a second one can hide what failed in the first. An attempt
# that is not compared is named, also when the time for all of them is used up.
all() {
  local kind=$1 id=$2 commit=${3:-} attempts n
  attempts=$(gh api "repos/$repo/actions/runs/$id" --jq .run_attempt) || attempts=
  if ! [[ $attempts =~ ^[0-9]+$ ]]; then echo "run $id" >> "$work/missed"; return 0; fi
  for ((n = 1; n <= attempts; n++)); do
    if [ "$n" -gt 5 ]; then echo "run $id, after attempt 5" >> "$work/missed"; break; fi
    if [ "$SECONDS" -ge "$budget" ] || ! timeout -k 5 "$limit" "$self" one "$kind" "$id" "$n" "$commit"; then
      echo "run $id, attempt $n" >> "$work/missed"
    fi
    rm -rf "$work/tree-$id-$n"
  done
}

ended="$completed and .updated_at >= \"$since\""
for file in ci.yml nightly.yml; do
  found=$(runs "$file" "$on_main and $ended" -f status=completed -f branch=main)
  while read -r id commit _; do
    if [ -n "$id" ] && git merge-base --is-ancestor "$commit" "$main"; then all "$file on main" "$id" "$commit"; fi
  done <<< "$found"
done
# A fork's pull request is not read, as for the ledger.
found=$(runs ci.yml "$ended and .event == \"pull_request\"" -f status=completed -f event=pull_request)
full=$(jq --arg since "$since" '(.workflow_runs | length) >= 50 and .workflow_runs[-1].created_at >= $since' "$work/runs.json")
while read -r id _; do
  if [ -n "$id" ]; then all "pull request" "$id"; fi
done <<< "$found"
# The list holds 50 runs. When the oldest of them began after the old ledger, another one can be missing.
if [ "$full" = true ]; then echo "each older run of a pull request, because the list holds only 50" >> "$work/missed"; fi

{
  printf '### What a cache of every unit would skip\n\n'
  printf '| Run | Attempt | Id | Result | Units | Would skip | Failed jobs to read |\n|---|---|---|---|---|---|---|\n'
  sed 's/\t/ | /g; s/^/| /; s/$/ |/' "$work/shadow"
  if [ -s "$work/missed" ]; then printf '\nNot compared:\n\n'; sed 's/^/- /' "$work/missed"; fi
} | tee -a "${GITHUB_STEP_SUMMARY:-/dev/null}"
suspects=$(awk -F '\t' '$7 != "-"' "$work/shadow" | wc -l)
if [ "$suspects" -gt 0 ]; then echo "::warning::$suspects runs failed in a job that ran units which a cache of every unit would skip. Read their logs."; fi
if [ -s "$work/missed" ]; then echo "::warning::$(grep -c . "$work/missed") runs are not compared"; fi
