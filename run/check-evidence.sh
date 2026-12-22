#!/usr/bin/env bash
# check-evidence.sh <repos.tsv> <clones-dir> <graph.json>
#
# Re-reads every fact of a graph.json that `mitos scan` wrote, with git and no Lean: for each
# fact, its `rev` is the commit that repos.tsv pins for its repository, `<rev>:<path>` is a blob
# whose bytes are UTF-8, and the bytes of the blob at the fact's span are the bytes of its key.
# Spans are UTF-8 byte offsets and byte lengths (core's `Span`).
#
# It compares bytes, never shell strings: a span and a key each go to a file and `cmp -s` compares
# the files, so a key that is the span's text with a byte trimmed (a trailing newline or NUL
# included) is a mismatch. Command substitution is never used on a blob, a span or a key.
#
# Exit 0 when at least one fact was compared and nothing mismatched, 1 otherwise (malformed JSON
# included), 2 on bad arguments or a missing tool.
set -u

usage() {
  echo "usage: check-evidence.sh <repos.tsv> <clones-dir> <graph.json>" >&2
  exit 2
}
[ "$#" -eq 3 ] || usage
repos=$1
clones=$2
graph=$3
for tool in git jq iconv cmp tail head wc base64 mktemp awk; do
  command -v "$tool" > /dev/null || { echo "check-evidence.sh: needs $tool" >&2; exit 2; }
done
[ -r "$repos" ] || { echo "check-evidence.sh: cannot read $repos" >&2; exit 2; }
[ -d "$clones" ] || { echo "check-evidence.sh: $clones is not a directory" >&2; exit 2; }
[ -r "$graph" ] || { echo "check-evidence.sh: cannot read $graph" >&2; exit 2; }

mismatches=0
compared=0
problem() { echo "mismatch: $1" >&2; mismatches=$((mismatches + 1)); }
finish() {
  echo "check-evidence: $compared spans compared, $mismatches mismatches"
  if [ "$compared" -ge 1 ] && [ "$mismatches" -eq 0 ]; then exit 0; fi
  exit 1
}

tmp=$(mktemp -d) || { echo "check-evidence.sh: cannot make a temporary directory" >&2; exit 2; }
trap 'rm -rf "$tmp"' EXIT

# repos.tsv: name -> commit.
declare -A commit_of
while IFS=$'\t' read -r name url commit licence extra || [ -n "$name" ]; do
  case $name in '' | '#'*) continue ;; esac
  case $name in
    *[!A-Za-z0-9_-]* | -*) echo "check-evidence.sh: bad repository name in $repos" >&2; exit 2 ;;
  esac
  if [ -n "${commit_of[$name]+set}" ] || [ -z "$url" ] || [ -z "$commit" ] || [ -z "$licence" ] ||
    [ -n "$extra" ]; then
    echo "check-evidence.sh: malformed or duplicate row for $name in $repos" >&2
    exit 2
  fi
  case $commit in
    *[!0-9a-f]*) echo "check-evidence.sh: bad commit for $name in $repos" >&2; exit 2 ;;
  esac
  [ "${#commit}" -eq 40 ] || { echo "check-evidence.sh: bad commit for $name in $repos" >&2; exit 2; }
  commit_of[$name]=$commit
done < "$repos"
[ "${#commit_of[@]}" -gt 0 ] || { echo "check-evidence.sh: $repos has no repository" >&2; exit 2; }
for name in "${!commit_of[@]}"; do
  [ -d "$clones/$name.git" ] || { echo "check-evidence.sh: no clone $clones/$name.git" >&2; exit 2; }
done

# The commits as a JSON object, built from the table's own bytes.
commits_json=$(
  for name in "${!commit_of[@]}"; do printf '%s\t%s\n' "$name" "${commit_of[$name]}"; done |
    jq -R -n '[inputs | split("\t") | {(.[0]): .[1]}] | add'
) || { echo "check-evidence.sh: cannot read $repos" >&2; exit 2; }

# A graph.json that is not the JSON of a run: facts and edges arrays and the counts.
if ! jq -e '(type == "object") and (.facts | type == "array") and (.edges | type == "array")' \
  "$graph" > /dev/null 2>&1; then
  problem "$graph is not a graph.json (not JSON, or no facts and edges)"
  finish
fi

# One line per fact: OK with the pieces to check, or BAD when a field is missing, has the wrong
# type, names a repository that repos.tsv lacks, carries another commit, or holds a path or a key
# that no run reads (a tab, a newline or a NUL).
jq -r --argjson commits "$commits_json" '
  def okint: type == "number" and . >= 0 and . == floor and . < 1e15;
  def clean: (contains("\u0000") or contains("\n") or contains("\t")) | not;
  .facts | to_entries[] | .key as $i | .value as $f |
  if ($f | type) == "object"
    and ($f.id | okint) and ($f.repo | type) == "string" and ($f.rev | type) == "string"
    and ($f.path | type) == "string" and ($f.fact | type) == "object"
    and ($f.fact.ident | type) == "object" and ($f.fact.ident.key | type) == "string"
    and ($f.fact.span | type) == "object" and ($f.fact.span.start | okint)
    and ($f.fact.span.len | okint)
    and ($commits[$f.repo] == $f.rev) and ($f.path != "") and ($f.path | clean)
    and ($f.fact.ident.key | contains("\u0000") | not)
  then "OK\t\($i)\t\($f.repo)\t\($f.rev)\t\($f.path | @base64)\t\($f.fact.span.start | floor | tostring)\t\($f.fact.span.len | floor | tostring)\t\($f.fact.ident.key | @base64)"
  else "BAD\t\($i)" end' "$graph" > "$tmp/facts.tsv" 2> "$tmp/jq.err" || {
  problem "jq cannot read the facts of $graph: $(head -c 300 "$tmp/jq.err" | tr -c '[:print:]' '?')"
  finish
}

declare -A blob_state # "<repo>/<pathb64>" -> the blob's file, or "bad"
blobs=0
while IFS=$'\t' read -r tag idx repo rev path_b64 start len key_b64 || [ -n "$tag" ]; do
  if [ "$tag" != OK ]; then
    problem "fact $idx lacks a field, has one of the wrong type, names an unknown repository, carries another commit, or holds a path or key no run reads"
    continue
  fi
  compared=$((compared + 1))
  key="$repo/$path_b64"
  if [ -z "${blob_state[$key]+set}" ]; then
    path=$(printf '%s' "$path_b64" | base64 -d)
    blobs=$((blobs + 1))
    file="$tmp/blob.$blobs"
    if ! git -C "$clones/$repo.git" cat-file blob "$rev:$path" > "$file" 2> /dev/null; then
      blob_state[$key]=bad
      problem "fact $idx: $rev:$path is not a blob of $repo"
    elif ! iconv -f UTF-8 -t UTF-8 "$file" > /dev/null 2>&1; then
      blob_state[$key]=bad
      problem "fact $idx: the blob at $rev:$path of $repo is not UTF-8"
    else
      blob_state[$key]=$file
    fi
  fi
  file=${blob_state[$key]}
  [ "$file" != bad ] || { problem "fact $idx: its blob is not readable"; continue; }
  size=$(wc -c < "$file")
  if [ $((start + len)) -gt "$size" ]; then
    problem "fact $idx: its span (start $start, length $len) runs past the end of the blob ($size bytes)"
    continue
  fi
  tail -c +$((start + 1)) "$file" | head -c "$len" > "$tmp/span"
  printf '%s' "$key_b64" | base64 -d > "$tmp/key"
  cmp -s "$tmp/span" "$tmp/key" || problem "fact $idx: the key is not the bytes of its span"
done < "$tmp/facts.tsv"

nfacts=$(jq '.facts | length' "$graph")
[ "$compared" -eq "$nfacts" ] || problem "$compared facts compared, but the file holds $nfacts"

# Every fact of an edge's chain is a fact of the file, equal to it.
if ! jq -e '
  (.facts | map({key: (.id | tostring), value: .}) | from_entries) as $byid |
  [.edges[] | .chain | (.requirement, .provision, (.via[]?))] |
  all(. as $x | ($x | type) == "object" and ($byid[($x.id | tostring)] == $x))' "$graph" \
  > /dev/null 2>&1; then
  problem "an edge's chain names a fact that the file does not hold, or holds another one"
fi

# graph.md, when it sits beside graph.json: each count line is the length of its array.
md="$(dirname -- "$graph")/graph.md"
if [ -f "$md" ]; then
  expected=$(jq -r '
    "repositories \(.repos | length)", "plugins \(.plugins | length)", "readings \(.readings)",
    "facts \(.facts | length)", "refused \(.refused | length)", "edges \(.edges | length)",
    "unresolved \(.unresolved | length)", "files \(.files | length)",
    "skipped \(.skipped | length)", "excluded \(.excluded | length)", "notUtf8 \(.notUtf8Paths)", "pinned \(.pinned | length)",
    "pairs \(.pinnedPairs | length)"' "$graph" 2> /dev/null) || expected=
  if [ -z "$expected" ]; then
    problem "graph.json lacks a count that graph.md prints"
  else
    while read -r label want; do
      got=$(awk -v l="$label" '$1 == l ":" && NF == 2 { print $2; exit }' "$md")
      [ "$got" = "$want" ] || problem "graph.md says $label: ${got:-nothing}, graph.json has $want"
    done <<< "$expected"
  fi
fi

finish
