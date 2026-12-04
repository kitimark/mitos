#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
gate="$root/.lake/build/bin/mitos-gate"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/bin"
cat > "$work/bin/blocked" <<'STUB'
#!/bin/sh
printf '%s\n' "$0 $*" >> "$CALLS"
exit 90
STUB
chmod +x "$work/bin/blocked"
for tool in git gh curl wget ssh; do ln -s blocked "$work/bin/$tool"; done

cd "$work"
jq 'walk(if type == "string" then ({"aaa": ("a"*40), "ar": ("c"*40),
  "bbb": ("b"*40), "e49e025": ("e"*40)}[.] // .) else . end)' \
  "$root/gate/land-fixtures/queue.json" > push.json
jq '.prs = [.prs[0] | .pushes = [{byUpdater:true, before:.head, after:.base.replay}] |
  .head = .base.replay | .base = {kind:"current"}]' push.json > merge.json
jq '.prs[0].gate = "cancelled"' merge.json > rerun.json
jq '.prs = [.prs[1] | .base = {kind:"current"}] | .pr = .prs[0].pr' push.json > local.json

printf '%s\n' '{"number":153,"body":"Closes #41"}' > pull.json
printf '%s\n' '{"number":41,"repository_url":"https://api.github.com/repos/acme/widgets","state":"open"}' > issue-41.json
closes=$("$gate" land-closes acme/widgets pull.json . | jq -ce '.closes | select(. == [41])')
jq '.prs[1].words = [.prs[0].words[0] + {about: .prs[1].head, said: 901}]' push.json > report.json
"$gate" land-answers report.json > report-answers.json
main=$(jq -r .main merge.json)
merged=$(jq -nc --arg main "$main" '{kind:"merged", main:$main}')

for action in push merge rerun local; do
  decision=$("$gate" land "$action.json")
  if [ "$action" = local ]; then
    jq -e '.step.kind == "merge"' <<<"$decision" >/dev/null
  else
    jq -e --arg action "$action" '.plan.kind == $action' <<<"$decision" >/dev/null
  fi
  pr=$(jq -r .pr "$action.json")
  answers=$(jq -ce --argjson pr "$pr" '.answers | map(select(.pr != $pr)) | select(length > 0)' report-answers.json)
  head=$(jq -r --argjson pr "$pr" '.prs[] | select(.pr == $pr) | .head' "$action.json")
  status=0
  env -i PATH="$work/bin:/usr/bin:/bin" HOME="$work" CALLS="$work/calls" \
    LAND_MERGE=on LAND_PLAN="$(jq -c .plan <<<"$decision")" LAND_PR="$pr" \
    LAND_ANSWERS="$answers" LAND_CLOSES="$closes" LAND_APPLY_RESULT=success LAND_APPLIED="$merged" LAND_HEAD="$head" \
    "$root/.claude/scripts/land.sh" "$pr" >out 2>err || status=$?
  [ "$status" = 2 ] && [ ! -s out ] && grep -Fxq 'usage: land.sh queue [--limit N]' err || {
    echo "numeric Land invocation did not refuse the former $action case" >&2; exit 1
  }
  [ ! -e calls ] || { cat calls >&2; exit 1; }
done

for path in .github/workflows/land.{yml,yaml} \
  .github/scripts/land-{decide,apply,report,recheck-ordinary,digest}.sh \
  .claude/scripts/lib/land-snapshot.sh; do
  if [ -e "$root/$path" ] || [ -L "$root/$path" ]; then
    echo "retired Land entry point exists: $path" >&2; exit 1
  fi
done
printf '%s\n' 'Former push, merge, retry and numeric merge inputs have no Land writer.'
