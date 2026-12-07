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
printf '%s\n' '{"number":153,"body":"Closes #41"}' > pull.json
printf '%s\n' '{"number":41,"repository_url":"https://api.github.com/repos/acme/widgets","state":"open"}' > issue-41.json
closes=$("$gate" land-closes acme/widgets pull.json . | jq -ce '.closes | select(. == [41])')
head=$(printf 'a%.0s' {1..40})
replay=$(printf 'c%.0s' {1..40})
main=$(printf 'e%.0s' {1..40})
merged=$(jq -nc --arg main "$main" '{kind:"merged", main:$main}')

for action in push merge rerun local; do
  case $action in
    push) plan=$(jq -nc --arg s "$head" --arg r "$replay" '{kind:"push", pr:153, from:$s, to:$r}') ;;
    merge) plan=$(jq -nc --arg h "$replay" '{kind:"merge", pr:153, head:$h}') ;;
    rerun) plan=$(jq -nc '{kind:"rerun", pr:153}') ;;
    local) plan=$(jq -nc '{kind:"none"}') ;;
  esac
  status=0
  env -i PATH="$work/bin:/usr/bin:/bin" HOME="$work" CALLS="$work/calls" \
    LAND_MERGE=on LAND_PLAN="$plan" LAND_PR=153 \
    LAND_ANSWERS='[{"pr":154,"text":"waiting"}]' LAND_CLOSES="$closes" LAND_APPLY_RESULT=success LAND_APPLIED="$merged" LAND_HEAD="$head" \
    "$root/.claude/scripts/land.sh" 153 >out 2>err || status=$?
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
