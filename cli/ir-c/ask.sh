#!/bin/bash
# Stands in for `mitos` until `mitos ask` reads C: mitos-coverage run --mitos cli/ir-c/ask.sh c/ cpp/
# IR is mitos-ir, and IR_C is this reader. It answers the two questions of a case from one walk.
case "$2" in "") echo "mitos for C"; exit;; esac
one() {
  a=$("${IR:?}" reach "${IR_C:?}" . "$1" "$2" 2>&1)
  [ -n "$LOG" ] && printf '%s -> %s: %s\n' "$1" "$2" "$(echo "$a" | tr '\n' ' ' | cut -c1-300)" >> "$LOG"
  case "$a" in *"check false"*|*"refuses it"*) exit 9;; "YES "*|"NO "*|OPEN*|NAME*) ;; *) echo "$a" >&2; exit 9;; esac
}
if [ "$3" = --to ]; then
  one "$2" "$4"; case "$a" in "YES "*) echo '{"leads": "yes"}';; "NO "*) echo '{"leads": "no"}';; OPEN*) echo '{"leads": "unknown"}';; *) echo "$a" >&2; exit 9;; esac
else # who leads there: of the names that the cases start from
  names= all=true
  for f in start main app.start Runner.start; do one $f "$2"; case "$a" in "YES "*) names="$names, {\"name\": \"$f\"}";; OPEN*) all=false;; esac; done
  echo "{\"reached\": [${names#, }], \"complete\": $all}"
fi
