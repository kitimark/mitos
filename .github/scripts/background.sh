#!/usr/bin/env bash
# Runs a command beside the later steps of the same job.
#   background.sh start <name> <command>...   starts it, and returns at once
#   background.sh wait <name>                 prints its log as it grows, and exits with its exit code
# A command that ended without an exit code, as when it was killed, fails the wait. The command must
# not write GITHUB_ENV, GITHUB_PATH or GITHUB_OUTPUT: those files belong to the step that starts it.
set -euo pipefail
fail() { echo "::error::background.sh: $*" >&2; exit 1; }

verb=${1:-} name=${2:-}
[[ $name =~ ^[a-z][a-z-]*$ ]] || fail "usage: background.sh start <name> <command>... | wait <name>"
dir=${RUNNER_TEMP:?}/background/$name

case $verb in
  start)
    shift 2
    [ $# -gt 0 ] || fail "start $name needs a command"
    mkdir -p "$RUNNER_TEMP/background"
    mkdir "$dir" || fail "$name was started before"
    : > "$dir/log"
    # The step ends when nothing holds its output, so the command gets files of its own.
    # shellcheck disable=SC2016 # the inner shell expands these
    env -u GITHUB_ENV -u GITHUB_PATH -u GITHUB_OUTPUT nohup bash -c '
      dir=$1; shift
      status=0
      "$@" || status=$?
      echo "$status" > "$dir/status.new" && mv "$dir/status.new" "$dir/status"
    ' background "$dir" "$@" < /dev/null > "$dir/log" 2>&1 &
    echo "$!" > "$dir/pid"
    echo "$name runs in the background. Its log is in the step that waits for it."
    ;;
  wait)
    [ $# -eq 2 ] || fail "wait takes one name"
    [ -s "$dir/pid" ] || fail "$name was not started"
    if [ -s "$dir/status" ]; then
      cat "$dir/log"
    else
      # tail notices up to a second late that the command ended, so only follow a running one.
      tail -n +1 -f --pid="$(cat "$dir/pid")" "$dir/log"
    fi
    [ -s "$dir/status" ] || fail "$name ended without an exit code"
    status=$(cat "$dir/status")
    [ "$status" = 0 ] || echo "::error::$name failed with exit code $status; its log is above"
    exit "$status"
    ;;
  *) fail "unknown command ${verb:-(none)}" ;;
esac
