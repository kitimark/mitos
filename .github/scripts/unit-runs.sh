#!/usr/bin/env bash
# How unit-ledger.sh, unit-shadow.sh and units-report.sh read the runs of CI. They source it, from the root of the
# checkout.
repo=${GITHUB_REPOSITORY:?}
[[ $repo =~ ^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ ]] || exit 2
work=${RUNNER_TEMP:?}/ledger
# shellcheck disable=SC2034 # the scripts read it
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
# shellcheck disable=SC2034 # the scripts read these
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

# The run whose ledger a pull request's run skipped suites by, or `none`. The name of a step says it. Nothing when no
# step does.
used_ledger() {
  jq -r '[.jobs[] | select(.name | startswith("units-report (")) | .steps[]?.name | capture("^Ledger (?<id>none|[0-9]+)$").id][0]
    // empty' "$work/jobs.json"
}

# fetch_ledger <run id> <file>: the ledger that the run wrote. Fails when it is gone or does not unpack.
fetch_ledger() {
  local artifact
  rm -f "$2"
  gh api "repos/$repo/actions/runs/$1/artifacts?per_page=100" > "$work/artifacts.json" &&
    artifact=$(jq -r '[.artifacts[] | select(.name == "unit-ledger" and .expired == false)][0].id // empty' "$work/artifacts.json") &&
    [[ $artifact =~ ^[0-9]+$ ]] &&
    gh api "repos/$repo/actions/artifacts/$artifact/zip" > "$work/ledger.zip" &&
    unzip -p "$work/ledger.zip" new > "$2.part" && mv "$2.part" "$2"
}

# skipped_by <none or run id>: the file with that ledger, or `-` for none. Fails unless a run of unit-ledger.yml on
# main's own branch wrote it.
skipped_by() {
  if [ "$1" = none ]; then echo -; return 0; fi
  gh api "repos/$repo/actions/runs/$1" > "$work/used.json" &&
    jq -e --arg repo "$repo" "select(.path == \".github/workflows/unit-ledger.yml\" and .head_repository.full_name == \$repo
      and $on_main)" "$work/used.json" > /dev/null &&
    { [ -f "$work/used-$1" ] || fetch_ledger "$1" "$work/used-$1"; } && echo "$work/used-$1"
}
