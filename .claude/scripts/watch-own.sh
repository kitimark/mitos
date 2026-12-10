#!/usr/bin/env bash
set -u

die() { printf 'watch-own: %s\n' "$1" >&2; exit 1; }

usage="usage: watch-own.sh <state-dir> assign|unassign <n> <login>, label|unlabel <n> <label>, merge|close <n>, or comment <id>"
[ $# -ge 3 ] || die "$usage"
dir=$1 kind=$2 n=$3 value=${4:-}
if [ "$kind" = comment ]; then
  [[ $n =~ ^[1-9][0-9]{0,15}$ ]] || die "$usage"
else
  [[ $n =~ ^[0-9]{1,9}$ ]] || die "$usage"
fi
case $kind in
  assign | unassign | label | unlabel)
    [ $# -eq 4 ] || die "$usage"
    [[ $value =~ ^[^[:space:][:cntrl:]]{1,50}$ ]] || die "the value must be one word of at most 50 characters" ;;
  merge | close | comment)
    [ $# -eq 3 ] || die "$usage" ;;
  *) die "$usage" ;;
esac
command -v flock >/dev/null 2>&1 || die "flock is not installed"
if [ -n "${WATCH_NOW:-}" ]; then now=$WATCH_NOW; else now=$(date -u +%s); fi
[[ $now =~ ^[0-9]{1,12}$ ]] || die "WATCH_NOW must be epoch seconds"

mkdir -p "$dir" 2>/dev/null || die "cannot make the state directory"
exec 8>>"$dir/own.lock" || die "cannot write the state directory"
flock -w 2 8 || die "cannot lock the own-writes file"
if [ "$kind" = comment ]; then
  printf '%s\n' "$n" >>"$dir/own-comments" || die "cannot record the comment"
  exit 0
fi
printf '%s %s %s%s\n' "$now" "$kind" "$n" "${value:+ $value}" >>"$dir/own-writes" || die "cannot record the write"
