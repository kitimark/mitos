#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/bin"
# Each line of $work/states answers one read of the run. The last line repeats.
cat > "$work/bin/gh" <<'STUB'
#!/usr/bin/env bash
set -euo pipefail
printf '%s\n' "$*" >> "$STUB_WORK/calls"
case $* in
  "api -X POST repos/owner/repo/actions/workflows/ci.yml/dispatches -f ref=main -F return_run_details=true --jq .workflow_run_id")
    [ "$DISPATCH" != refused ] || exit 1
    echo "$DISPATCH" ;;
  "api repos/owner/repo/actions/runs/77 --jq "*)
    state=$(head -n 1 "$STUB_WORK/states")
    if [ "$(wc -l < "$STUB_WORK/states")" -gt 1 ]; then sed -i 1d "$STUB_WORK/states"; fi
    [ "$state" != down ] || exit 1
    echo "$state" ;;
  *) echo "unexpected call: $*" >&2; exit 8 ;;
esac
STUB
chmod +x "$work/bin/gh"
check() {
  local name=$1 dispatch=$2 want=$3 text=$4 status=0
  shift 4
  printf '%s\n' "$@" > "$work/states"
  : > "$work/calls"
  : > "$work/summary"
  PATH="$work/bin:$PATH" STUB_WORK="$work" DISPATCH=$dispatch GITHUB_REPOSITORY=owner/repo POLL_SECONDS=0 \
    GITHUB_STEP_SUMMARY="$work/summary" timeout 20 "$root/.github/scripts/ci-on-main.sh" > "$work/out" 2>&1 || status=$?
  if [ "$status" -ne "$want" ] || ! grep -qF -- "$text" "$work/out"; then
    echo "FAIL $name: exit $status, wanted $want with: $text"; cat "$work/out"; exit 1
  fi
  echo "ok   $name"
}
check 'waits, then passes with the run' 77 0 'ended success' 'queued null' 'in_progress null' 'completed success'
[ "$(wc -l < "$work/calls")" -eq 4 ]
grep -qx '### ci on main: success' "$work/summary"
for conclusion in failure cancelled timed_out skipped neutral action_required null; do
  check "a run that ends $conclusion fails" 77 1 "ended $conclusion" "completed $conclusion"
  grep -qx "### ci on main: $conclusion" "$work/summary"
done
check 'four failed reads in a row are retried' 77 0 'ended success' down down down down 'in_progress null' down 'completed success'
check 'five failed reads in a row fail' 77 1 'five reads in a row' down down down down down 'completed success'
check 'a refused dispatch fails' refused 1 'named no run' 'completed success'
check 'a dispatch that names no run fails' null 1 'named no run' 'completed success'
[ "$(wc -l < "$work/calls")" -eq 1 ]
echo 'ci-on-main: done'
