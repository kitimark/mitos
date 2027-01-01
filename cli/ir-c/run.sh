#!/bin/bash
# run.sh <mitos-ir> <ir-c> <scratch> [case]: what each program really does, and what the question answers.
here=$(cd "$(dirname "$0")" && pwd); ir=$1; rd=$2; out=${3:?}; only=$4
declare -A n
for f in "$here"/cases/${only:-*}.c; do
  c=$(basename "$f" .c); d=$out/$c; mkdir -p "$d"
  printf '#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\nvoid target(void);\nvoid start(void);\n' > "$d/head.h"
  printf '#include "head.h"\nvoid target(void) { puts("HIT"); fflush(stdout); }\nint main(void) { start(); return 0; }\n' > "$d/main.c"
  awk -v d="$d" 'BEGIN { o = d "/a.c" } /^\/\/- / { o = d "/" $2; next } { print > o }' "$f"
  read -r _ want from < "$f"; from=${from:-start}
  ${CLANG:-/usr/bin/clang} -w -rdynamic -o "$d/prog" "$d"/*.c -ldl -lpthread || { echo "BAD CASE $c"; continue; }
  real=no; "$d/prog" | grep -q HIT && real=yes
  [ $real = $want ] || echo "BAD TRUTH $c: $real"
  a=$("$ir" reach "$rd" "$d" $from target 2>&1 | tr '\n' ' ')
  case "$real $a" in
    "yes YES"*) k="right yes";; "no NO "*) k="right no";; *" OPEN"*) k="OPEN";; "yes NO "*) k="WRONG NO";; "no YES"*) k="too wide";; *) k="error";;
  esac
  case "$a" in *"check false"*) a="CHECK FAILED $a";; esac
  n[$k]=$((${n[$k]:-0} + 1)); printf '%-18s %-4s %-10s %s\n' "$c" $real "$k" "${a:0:150}"
done
for k in "right yes" "right no" OPEN "WRONG NO" "too wide" error; do echo "$k: ${n[$k]:-0}"; done
