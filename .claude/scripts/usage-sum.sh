#!/usr/bin/env bash
set -u

say() { printf 'usage-sum: %s\n' "$1"; }
die() { say "$1" >&2; exit 1; }

usage="usage: usage-sum.sh [--tokens] <file.jsonl | directory>..."
tokens_only=0
if [ "${1-}" = "--tokens" ]; then tokens_only=1; shift; fi
[ $# -ge 1 ] || { say "$usage" >&2; exit 2; }
command -v jq >/dev/null 2>&1 || die "jq is not installed"

files=()
for arg in "$@"; do
  if [ -d "$arg" ]; then
    # A failed find (an unreadable folder) would give a partial total, so it stops the sum.
    found=$(find "$arg" -type f -name '*.jsonl') || die "could not list every journal under $arg"
    while IFS= read -r f; do [ -n "$f" ] && files+=("$f"); done < <(printf '%s\n' "$found" | sort)
  elif [ -f "$arg" ]; then
    files+=("$arg")
  else
    die "no such file or directory: $arg"
  fi
done

# A transcript repeats a message's usage on every content block of that message.
# After a refusal fallback, usage.iterations lists every billed attempt, and the top-level
# fields cover only the attempt that produced the message.
sums='
  def attempts: .message.usage
    | if (.iterations | type) == "array" and (.iterations | length) > 0 then .iterations else [.] end;
  def total(f): [attempts[] | .[f] // 0] | add;
  def count: type == "number" and . >= 0 and . == floor;
  [ inputs | fromjson? | select(type == "object" and .type == "assistant")
    | select(.message.model != "<synthetic>")
    | if $tokens_only == 1 and (all(attempts[]; (.output_tokens | count) and (.cache_read_input_tokens | count)) | not)
      then error("pilot tokens unavailable: missing or invalid output or cache-read count") else . end
    | select((.message.usage | type) == "object")
    | {id: (.message.id // ("line" + (input_line_number | tostring))), u: {input_tokens: total("input_tokens"), output_tokens: total("output_tokens"),
                      cache_read_input_tokens: total("cache_read_input_tokens"),
                      cache_creation_input_tokens: total("cache_creation_input_tokens")}} ]
  | unique_by(.id)
  | if length == 0 then empty else
      [length,
       (map(.u.input_tokens // 0) | add),
       (map(.u.output_tokens // 0) | add),
       (map(.u.cache_read_input_tokens // 0) | add),
       (map(.u.cache_creation_input_tokens // 0) | add)] | @tsv
    end'

rows=$(mktemp) || die "mktemp failed"
trap 'rm -f "$rows"' EXIT
for f in "${files[@]}"; do
  line=$(jq -R -n -r --argjson tokens_only "$tokens_only" "$sums" <"$f") || die "jq failed on $f"
  [ -n "$line" ] || continue
  dir=$(basename "$(dirname "$f")")
  case $dir in wf_*) wf=$dir ;; *) wf=- ;; esac
  printf '%s\t%s\t%s\n' "$f" "$wf" "$line" >>"$rows"
done
[ -s "$rows" ] || die "no usage found"

# An attempt's tokens for the pilot report: output plus cache-read over every journal.
if [ "$tokens_only" = 1 ]; then
  awk 'BEGIN { FS = "\t" } { t += $5 + $6 } END { printf "%.0f\n", t }' "$rows"
  exit 0
fi

# %.0f, not %d: a long session's cache-read total passes 2^31 - 1, where some awks clip %d.
awk '
  function out(label, c, i, o, r, w) {
    printf "%-60s %6.0f %10.0f %10.0f %14.0f %14.0f\n", label, c, i, o, r, w
  }
  BEGIN {
    FS = "\t"
    printf "%-60s %6s %10s %10s %14s %14s\n", "journal", "calls", "input", "output", "cache-read", "cache-create"
  }
  {
    out($1, $3, $4, $5, $6, $7)
    for (k = 3; k <= 7; k++) tot[k] += $k
    if ($2 != "-") {
      if (!($2 in seen)) { seen[$2] = 1; order[++n] = $2 }
      for (k = 3; k <= 7; k++) wfs[$2, k] += $k
    }
  }
  END {
    for (j = 1; j <= n; j++) {
      w = order[j]
      out("workflow " w, wfs[w, 3], wfs[w, 4], wfs[w, 5], wfs[w, 6], wfs[w, 7])
    }
    out("total", tot[3], tot[4], tot[5], tot[6], tot[7])
  }' "$rows"
