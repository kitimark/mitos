#!/usr/bin/env bash
set -eu
[ "$#" = 4 ] || exit 2
repo=$1 pr=$2 head=$3 dir=$4
[[ $repo =~ ^[A-Za-z0-9_-]+/[A-Za-z0-9_.-]+$ && $repo != */. && $repo != */.. &&
   $pr =~ ^[1-9][0-9]{0,6}$ && $head =~ ^[0-9a-f]{40}$ ]] || exit 2

read_into() {
  local name=$1
  shift
  gh api --hostname github.com "$@" >"$dir/$name.part" && mv -- "$dir/$name.part" "$dir/$name.json"
}

read_into "ordinary-checks-$pr" "repos/$repo/commits/$head/check-runs?check_name=gate&filter=all&per_page=100" --paginate --slurp
run=$(jq -er --arg h "$head" --arg r "$repo" '
  [.[] | .check_runs[] | select(.name == "gate" and .app.slug == "github-actions" and .head_sha == $h)]
  | max_by(.id)
  | .details_url | strings | select(startswith("https://github.com/" + $r + "/actions/runs/"))
  | split("/") | .[-3]' "$dir/ordinary-checks-$pr.json")
[[ $run =~ ^[1-9][0-9]{0,19}$ ]] || exit 1
read_into "ordinary-run-$pr" "repos/$repo/actions/runs/$run"
attempt=$(jq -er '.run_attempt | numbers' "$dir/ordinary-run-$pr.json")
[[ $attempt =~ ^[1-9][0-9]{0,4}$ ]] || exit 1
read_into "ordinary-jobs-$pr" "repos/$repo/actions/runs/$run/attempts/$attempt/jobs?per_page=100" --paginate --slurp
if jq -e '.status == "completed" and (.conclusion == "cancelled" or .conclusion == "failure")' "$dir/ordinary-run-$pr.json" >/dev/null; then
  cancelled=$(jq -r '.[].jobs[] | select(.conclusion == "cancelled") | .id | numbers' "$dir/ordinary-jobs-$pr.json")
  for id in $cancelled; do
    [[ $id =~ ^[1-9][0-9]{0,19}$ ]] || exit 1
    read_into "ordinary-notes-$pr-$id" "repos/$repo/check-runs/$id/annotations?per_page=100" --paginate --slurp
  done
fi
