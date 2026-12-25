#!/usr/bin/env bash
# Update main's ledger of the CI units that passed (plan/ci-cache.md, Receipts). CI skips nothing on it yet.
# What a run did comes from GitHub's own list of its jobs, never from a file that the run wrote.
# Usage: unit-ledger.sh   on a full checkout of main, with the gate built. It writes $RUNNER_TEMP/ledger/new,
# and the job output `run` when ci.yml has to run on main, because a unit has no receipt.
set -euo pipefail
shopt -s inherit_errexit
cd "$(dirname "$0")/../.."
repo=${GITHUB_REPOSITORY:?}
[[ $repo =~ ^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ ]] || exit 2
work=${RUNNER_TEMP:?}/ledger
gate=${MITOS_GATE:-.lake/build/bin/mitos-gate}
rm -rf "$work" && mkdir -p "$work"
main=$(git rev-parse HEAD)

# runs <workflow> <jq filter> [<api field>...]: "<id> <head> <created>" of each run of this repository that the
# filter takes, newest first. A tag's run also carries the tag's name as its branch, so the caller checks
# that main holds the head.
runs() {
  local file=$1 filter=$2
  shift 2
  gh api -X GET "repos/$repo/actions/workflows/$file/runs" -f per_page=50 "$@" > "$work/runs.json"
  jq -e '.workflow_runs | type == "array"' "$work/runs.json" > /dev/null
  jq -r --arg repo "$repo" --arg path ".github/workflows/$file" ".workflow_runs[]
    | select(.path == \$path and .head_repository.full_name == \$repo)
    | select($filter) | \"\\(.id) \\(.head_sha) \\(.created_at)\"" "$work/runs.json"
}
completed='.status == "completed"'
on_main='.head_branch == "main" and (.event | IN("schedule", "workflow_dispatch", "push", "workflow_run"))'

sources=()
# add <run id> <commit>: the run with its jobs. Main's commit <commit> has the files that the run tested.
add() {
  local id=$1 commit=$2
  gh api "repos/$repo/actions/runs/$id" > "$work/run.json"
  { jq -er '[.id, (.updated_at | fromdate), .conclusion] | map(tostring) | join("\t")' "$work/run.json"
    jq -r '.jobs[] | [.name, .conclusion] | map(tostring) | join("\t")' "$work/jobs.json"; } > "$work/$id.run"
  if [ ! -d "$work/$commit" ]; then git worktree add --quiet --detach "$work/$commit" "$commit"; fi
  sources+=("$work/$id.run" "$work/$commit")
}
# jobs <run id>: the whole list of the run's jobs, with no name that would read as two fields or two lines.
jobs() {
  gh api "repos/$repo/actions/runs/$1/jobs?per_page=100" > "$work/jobs.json"
  jq -e '.total_count == (.jobs | length) and all(.jobs[]; .name | test("[\\t\\n\\r]") | not)' "$work/jobs.json" > /dev/null
}

# The newest ledger that a run of this workflow on main wrote, and the commits of main since then.
since='' commits=("$main")
found=$(runs unit-ledger.yml "$completed and $on_main and .conclusion == \"success\"" -f status=completed -f branch=main)
read -r id commit created <<< "${found%%$'\n'*}"
if [ -n "$id" ] && git merge-base --is-ancestor "$commit" "$main"; then
  gh api "repos/$repo/actions/runs/$id/artifacts?per_page=100" > "$work/artifacts.json"
  artifact=$(jq -r '[.artifacts[] | select(.name == "unit-ledger" and .expired == false)][0].id // empty' "$work/artifacts.json")
  if [[ $artifact =~ ^[0-9]+$ ]]; then
    gh api "repos/$repo/actions/artifacts/$artifact/zip" > "$work/old.zip"
    if unzip -p "$work/old.zip" new > "$work/old"; then
      echo "Old ledger: run $id"
      since=$created
      mapfile -t commits < <(git rev-list --first-parent -n 20 "$commit..$main")
    else
      rm -f "$work/old"
      echo "::warning::the ledger of run $id does not unpack, so this one starts empty"
    fi
  fi
fi

# The runs on main that ended since the old ledger's run began, green or not: one that failed can prove a
# receipt wrong, also when it was cancelled after a job failed. With no old ledger, the newest run of each workflow.
for file in ci.yml nightly.yml; do
  ended="$completed and .updated_at >= \"$since\""
  found=$(runs "$file" "$on_main and $ended" -f status=completed -f branch=main)
  while read -r id commit _; do
    if [ -n "$id" ] && git merge-base --is-ancestor "$commit" "$main"; then
      echo "$file on main: run $id at $commit"
      jobs "$id"
      add "$id" "$commit"
      if [ -z "$since" ]; then break; fi
    fi
  done <<< "$found"
done

# The run of the pull request that made each of these commits. It tested a merge of its head into a base that
# GitHub's record does not name, so the name of one of its jobs holds the commit it checked out. The run
# counts only when that commit has exactly the files of main's commit.
for commit in "${commits[@]}"; do
  gh api "repos/$repo/commits/$commit/pulls" > "$work/pulls.json"
  jq -e 'type == "array"' "$work/pulls.json" > /dev/null
  found=$(jq -r --arg sha "$commit" --arg repo "$repo" '[.[] | select(.merge_commit_sha == $sha
    and .head.repo.full_name == $repo)][0] // empty | "\(.number) \(.head.sha)"' "$work/pulls.json")
  [ -n "$found" ] || continue
  read -r pr head <<< "$found"
  # The run can still be open, because GitHub merges when `gate` passes and a job that only warns can take longer.
  found=$(runs ci.yml ".event == \"pull_request\" and .head_sha == \"$head\"" -f event=pull_request -f head_sha="$head")
  while read -r id _; do
    [ -n "$id" ] || continue
    jobs "$id"
    jq -e 'any(.jobs[]; .name == "gate" and .conclusion == "success")' "$work/jobs.json" > /dev/null || continue
    tested=$(jq -r '[.jobs[].name | capture("^units-report \\((?<sha>[0-9a-f]{40})\\)$").sha][0] // empty' "$work/jobs.json")
    if [ -n "$tested" ] && tree=$(gh api "repos/$repo/git/commits/$tested" --jq .tree.sha) &&
      [ "$tree" = "$(git rev-parse "$commit^{tree}")" ]
    then
      echo "Pull request #$pr: run $id tested the files of $commit"
      add "$id" "$commit"
      break
    fi
    echo "Pull request #$pr: run $id does not count, because it does not name a commit with the files of $commit"
  done <<< "$found"
done

"$gate" units ledger "$(date +%s)" "$work/old" "$work/new" "$work/missing" "${sources[@]}" |
  tee -a "${GITHUB_STEP_SUMMARY:-/dev/null}"
[ -f "$work/new" ] && [ -f "$work/missing" ]

# Units with a key and no receipt run now, once for each commit of main. A commit that already had a run gets no
# second one, so a red run is not repeated. When main has moved, its next update decides.
if [ -s "$work/missing" ]; then
  found=$(runs ci.yml "$on_main and .head_sha == \"$main\"" -f branch=main -f head_sha="$main")
  now=$(gh api "repos/$repo/git/ref/heads/main" --jq .object.sha)
  if [ -n "$found" ]; then
    echo "No run is started, because ci.yml already has one on $main"
  elif [ "$now" != "$main" ]; then
    echo "No run is started, because main has moved to $now"
  else
    echo "ci.yml has to run on main now"
    echo "run=true" >> "${GITHUB_OUTPUT:-/dev/null}"
  fi
fi
