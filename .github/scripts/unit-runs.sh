#!/usr/bin/env bash
# How unit-ledger.sh and unit-shadow.sh read the runs of CI. Both source it, from the root of the checkout.
repo=${GITHUB_REPOSITORY:?}
[[ $repo =~ ^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ ]] || exit 2
work=${RUNNER_TEMP:?}/ledger
# shellcheck disable=SC2034 # both scripts read it
gate=${MITOS_GATE:-.lake/build/bin/mitos-gate}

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
# shellcheck disable=SC2034 # both scripts read these
completed='.status == "completed"'
# shellcheck disable=SC2034
on_main='.head_branch == "main" and (.event | IN("schedule", "workflow_dispatch", "push", "workflow_run"))'

# jobs <route of a run or attempt>: the whole list of the run's jobs, with no name that would read as two fields or two lines.
jobs() {
  gh api "repos/$repo/$1/jobs?per_page=100" > "$work/jobs.json"
  jq -e '.total_count == (.jobs | length) and all(.jobs[]; .name | test("[\\t\\n\\r]") | not)' "$work/jobs.json" > /dev/null
}

# record <route of a run or attempt> <file>: the run with the jobs that `jobs` read, as the gate reads it.
record() {
  gh api "repos/$repo/$1" > "$work/run.json"
  { jq -er '[.id, (.updated_at | fromdate), .conclusion] | map(tostring) | join("\t")' "$work/run.json"
    jq -r '.jobs[] | [.name, .conclusion] | map(tostring) | join("\t")' "$work/jobs.json"; } > "$2"
}

# The commit that a pull request's run checked out. GitHub's record does not say it, so the name of a job does.
tested_commit() {
  jq -r '[.jobs[].name | capture("^units-report \\((?<sha>[0-9a-f]{40})\\)$").sha][0] // empty' "$work/jobs.json"
}
