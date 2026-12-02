#!/usr/bin/env bash
set -euo pipefail
merge_only=false
if [ "${1:-}" = --merge ]; then merge_only=true; shift; fi
[ "$#" = 4 ] || exit 2
repo=$1 issue=$2 previous=$3 fresh=$4
[ -f "$previous" ] && mkdir -- "$fresh" || exit 2
unset LAND_APP_TOKEN RECORD_APP_TOKEN LAND_GIT_TOKEN GITHUB_OUTPUT
decide=$(dirname "$0")/land-decide.sh
mode=--read-only
if [ "$merge_only" = true ]; then mode=--read-only-merge; fi
"$decide" "$mode" "$repo" "$issue" "$fresh" >&2
same_candidate() {
  local decision=${2:-$1/decision.json}
  jq -e --slurpfile old "$previous" --slurpfile record "$1/record.json" '
    ($old | length) == 1 and .ordinary != null and .ordinary == $old[0].ordinary
    and .plan == $old[0].plan and (.plan.kind == "merge" or .plan.kind == "push")
    and .next == .ordinary.pr and .next == $old[0].next and .next == .plan.pr
    and $record[0].outcome.kind == "decided" and $record[0].main == .ordinary.base and $record[0].mainAfter == .ordinary.base
    and .plan.onto == .ordinary.base and (.plan.head // .plan.expect) == .ordinary.head
  ' "$decision" >/dev/null
}
same_candidate "$fresh"
if [ "$merge_only" = false ]; then exit 0; fi

pr=$(jq -er 'select(.plan.kind == "merge") | .ordinary.pr' "$fresh/decision.json")
head=$(jq -er '.ordinary.head' "$fresh/decision.json")
base=$(jq -er '.ordinary.base' "$fresh/decision.json")
last=$fresh/final
get() { timeout -k 5 120 gh api "$@" </dev/null; }
get "repos/$repo/branches/main/protection" >"$fresh/live-protection.json"
"$decide" --read-only-merge "$repo" "$issue" "$last" >&2
same_candidate "$last"
queue_readable() {
  jq -e 'all(.notes[]; .unread == [] and all(.unmet[];
    IN("footer", "unanswered", "label", "entry", "author", "verdict",
       "owner-hold", "adverse-fail-unresolved", "adverse-hold-unresolved",
       "exact-head-ci-pending", "exact-head-ci-skipped", "exact-head-ci-cancelled", "exact-head-ci-failed")))' "$1" >/dev/null
}
for sample in "$fresh" "$last"; do
  jq -e '.unread == []' "$sample/record.json" >/dev/null
  queue_readable "$sample/snapshot.json"
  jq -en --slurpfile before "$sample/reads/protection.json" --slurpfile live "$fresh/live-protection.json" '
    def required: {enforce_admins, required_status_checks};
    ($before[0] | required) == ($live[0] | required)' >/dev/null
done
cmp -s "$fresh/reads/open.json" "$last/reads/open.json"
get --paginate --slurp "repos/$repo/pulls?state=open&per_page=100" >"$last/open-after.json"
cmp -s "$last/open-after.json" "$last/reads/open.json"
gate_dir=$(cd -- "$(dirname -- "$0")/../../gate" && pwd)
timeout -k 5 120 bash "$gate_dir/read-ordinary-ci.sh" "$repo" "$pr" "$head" "$last"
for input in ordinary-checks ordinary-run ordinary-jobs; do
  cmp -s "$last/$input-$pr.json" "$last/reads/$input-$pr.json"
done
timeout -k 5 120 python3 -IB "$gate_dir/land_current_review.py" "$repo" "$pr" "$head" "$base" >"$last/review-after.json"
cmp -s "$last/review-after.json" "$last/reads/review-observed-$pr.json"
gate=${MITOS_GATE:-.lake/build/bin/mitos-gate}
"$gate" snapshot --require-queue-git "$last/reads" >"$last/snapshot-after.json"
queue_readable "$last/snapshot-after.json"
"$gate" land "$last/snapshot-after.json" >"$last/decision-after.json"
same_candidate "$last" "$last/decision-after.json"
get "repos/$repo/pulls/$pr" >"$last/pull-after.json"
cmp -s "$last/pull-after.json" "$last/reads/review-after-$pr.json"
[ "$(get "repos/$repo/branches/main" --jq .commit.sha)" = "$base" ]
