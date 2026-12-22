#!/usr/bin/env bash
# background.sh starts a command and returns, and its wait shows the command's log and passes on its
# exit code. A failure or a kill in the background never reads as success.
set -euo pipefail
bg=$(cd "$(dirname "$0")" && pwd)/background.sh
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
export RUNNER_TEMP=$tmp
fail() { printf 'FAIL %s\n' "$*" >&2; cat "$tmp/out" >&2 || true; exit 1; }
# run <wanted exit code> <argument>...: background.sh's output is in $tmp/out.
run() {
  local want=$1 got=0; shift
  timeout 20 "$bg" "$@" > "$tmp/out" 2>&1 || got=$?
  [ "$got" = "$want" ] || fail "background.sh $* exited $got, wanted $want"
}
has() { grep -qF -- "$1" "$tmp/out" || fail "the output has no: $1"; }

# The command cannot end before the test writes this file, so a start that waited would time out.
run 0 start good bash -c 'echo first; until [ -e "$RUNNER_TEMP/go" ]; do sleep 0.1; done; echo last >&2'
[ ! -e "$tmp/background/good/status" ] || fail "start waited for the command"
touch "$tmp/go"
run 0 wait good; has first; has last
echo "ok   start returns while the command runs, and wait prints all of its log"

run 0 start bad bash -c 'echo why it broke; exit 7'
run 7 wait bad; has 'why it broke'; has '::error::bad failed with exit code 7'
echo "ok   a failed command fails the wait with its exit code and its log"

run 0 start absent "$tmp/no-such-command"
run 127 wait absent; has no-such-command
echo "ok   a command that does not exist fails the wait"

run 0 start killed bash -c 'echo began; kill -9 $PPID; sleep 0.2'
run 1 wait killed; has began; has 'killed ended without an exit code'
echo "ok   a command that was killed fails the wait"

GITHUB_PATH=$tmp/path run 0 start files bash -c 'echo "path=[${GITHUB_PATH:-}]"'
run 0 wait files; has 'path=[]'
echo "ok   the command does not see the step's GITHUB_PATH"

run 1 wait never; has 'never was not started'
run 1 start good true; has 'good was started before'
run 1 start empty; has 'needs a command'
run 1 start ../up true; has usage
run 1 stop good; has 'unknown command'
echo "ok   a wait without a start, a second start and a bad call are refused"
