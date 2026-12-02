#!/usr/bin/env bash
set -euo pipefail
[ "$#" = 4 ] || exit 2
repo=$1 issue=$2 previous=$3 fresh=$4
[ -f "$previous" ] && mkdir -- "$fresh" || exit 2
unset LAND_APP_TOKEN RECORD_APP_TOKEN LAND_GIT_TOKEN GITHUB_OUTPUT
"$(dirname "$0")/land-decide.sh" --read-only "$repo" "$issue" "$fresh" >&2
jq -e --slurpfile old "$previous" --slurpfile record "$fresh/record.json" '
  ($old | length) == 1 and .ordinary != null and .ordinary == $old[0].ordinary
  and .plan == $old[0].plan and (.plan.kind == "merge" or .plan.kind == "push")
  and .next == .ordinary.pr and .next == $old[0].next and .next == .plan.pr
  and $record[0].outcome.kind == "decided" and $record[0].main == .ordinary.base and $record[0].mainAfter == .ordinary.base
  and .plan.onto == .ordinary.base and (.plan.head // .plan.expect) == .ordinary.head
' "$fresh/decision.json" >/dev/null
