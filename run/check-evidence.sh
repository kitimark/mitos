#!/usr/bin/env bash
# check-evidence.sh <repos.tsv> <clones-dir> <graph.json>
#
# Re-reads every observation of a graph.json that `mitos scan` wrote, with git and no Lean: its `rev`
# is the commit that repos.tsv pins for its repository, `<rev>:<path>` is a blob whose bytes are
# UTF-8, and the bytes of the blob at each field's span are the bytes of the field's text. Its key is
# those texts, joined as the types that the file lists for its plugin say, and its site is the span of
# the field that its type names as the site. Each fact of an edge's
# chain is what the file's `view` makes of the observation with its id.
# Spans are UTF-8 byte offsets and byte lengths (core's `Span`).
#
# It compares bytes, never shell strings: a span and a text each go to a file and `cmp -s` compares
# the files, so a text that is the span's with a byte trimmed (a trailing newline or NUL
# included) is a mismatch. Command substitution is never used on a blob, a span or a text.
#
# Exit 0 when at least one field was compared and nothing mismatched, 1 otherwise (malformed JSON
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

# A graph.json that is not the JSON of a run: version 3, its arrays and the counts.
if ! jq -e '(type == "object") and (.version == 3) and
  ([.observations, .edges, .plugins, .view] | all(type == "array"))' "$graph" > /dev/null 2>&1; then
  problem "$graph is not a graph.json of version 3 (not JSON, or no observations, edges, plugins and view)"
  finish
fi

# One line per field: OK with the pieces to check. One BAD line for an observation that has no field
# or no site among them, whose field or place is missing, has the wrong type, names a repository that
# repos.tsv lacks, carries another commit, or holds a path or a text that no run reads (a tab or a
# newline in a path, a NUL in either).
jq -r --argjson commits "$commits_json" '
  def okint: type == "number" and . >= 0 and . == floor and . < 1e15;
  def clean: (contains("\u0000") or contains("\n") or contains("\t")) | not;
  def okspan: type == "object" and (.start | okint) and (.len | okint);
  .observations | to_entries[] | .key as $i | .value as $o |
  if ($o | type) == "object"
    and ($o.id | okint) and ($o.repo | type) == "string" and ($o.rev | type) == "string"
    and ($o.path | type) == "string" and ($o.obs | type) == "object"
    and ($o.obs.type | type) == "string" and ($o.obs.fields | type) == "array"
    and ($o.obs.fields | length > 0)
    and ($o.obs.fields | all(type == "object" and (.name | type) == "string" and (.span | okspan)
      and (.text | type) == "string" and (.text | contains("\u0000") | not)))
    and ($o.site as $s | $o.obs.fields | any(.span == $s))
    and ($commits[$o.repo] == $o.rev) and ($o.path != "") and ($o.path | clean)
  then $o.obs.fields[] | "OK\t\($i)\t\($o.repo)\t\($o.rev)\t\($o.path | @base64)\t\(.span.start | floor | tostring)\t\(.span.len | floor | tostring)\t\(.text | @base64)"
  else "BAD\t\($i)" end' "$graph" > "$tmp/fields.tsv" 2> "$tmp/jq.err" || {
  problem "jq cannot read the observations of $graph: $(head -c 300 "$tmp/jq.err" | tr -c '[:print:]' '?')"
  finish
}

declare -A blob_state # "<repo>/<pathb64>" -> the blob's file, or "bad"
declare -A blob_size  # the blob's file -> its bytes, counted once for all its fields
blobs=0
while IFS=$'\t' read -r tag idx repo rev path_b64 start len text_b64 || [ -n "$tag" ]; do
  if [ "$tag" != OK ]; then
    problem "observation $idx lacks a part, has one of the wrong type, names an unknown repository, carries another commit, or holds a path or text no run reads"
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
      problem "observation $idx: $rev:$path is not a blob of $repo"
    elif ! iconv -f UTF-8 -t UTF-8 "$file" > /dev/null 2>&1; then
      blob_state[$key]=bad
      problem "observation $idx: the blob at $rev:$path of $repo is not UTF-8"
    else
      blob_state[$key]=$file
      blob_size[$file]=$(wc -c < "$file")
    fi
  fi
  file=${blob_state[$key]}
  [ "$file" != bad ] || { problem "observation $idx: its blob is not readable"; continue; }
  size=${blob_size[$file]}
  if [ $((start + len)) -gt "$size" ]; then
    problem "observation $idx: its span (start $start, length $len) runs past the end of the blob ($size bytes)"
    continue
  fi
  tail -c +$((start + 1)) "$file" | head -c "$len" > "$tmp/span"
  printf '%s' "$text_b64" | base64 -d > "$tmp/text"
  cmp -s "$tmp/span" "$tmp/text" || problem "observation $idx: a field's text is not the bytes of its span"
done < "$tmp/fields.tsv"

nfields=$(jq '[.observations[].obs.fields | length] | add // 0' "$graph" 2> /dev/null) || nfields=unknown
[ "$compared" = "$nfields" ] ||
  problem "$compared fields compared, but the observations of the file hold $nfields"

# Every key is built from the texts of its observation, by the types that the file lists for the
# plugin, and a gap has none. A key part that gives no text, such as one that names a field the
# observation lacks, is an error of jq and so a mismatch. The site is the span of the field that the
# type names, whatever text the other fields hold.
if ! jq -e '
  (.plugins | map({key: .name, value: (.types | map({key: .name, value: .}) | from_entries)})
    | from_entries) as $types |
  .observations | all(. as $o |
    $types[$o.origin.extractor.name][$o.obs.type] as $t |
    ([$t.shapes[] | select(.fields == [$o.obs.fields[].name])] | first) as $sh |
    ($o.obs.fields | map({key: .name, value: .text}) | from_entries) as $text |
    ([$o.obs.fields[] | select(.name == $t.site)] | first) as $at |
    $sh != null and $o.gap == $t.gap and $at != null and $o.site == $at.span and
    $o.ident == (if $sh.key == null then null else
      {kind: $sh.key.kind,
       key: ([$sh.key.parts[] | (if .lit then .lit.text else $text[.field.name] end) |
         if type == "string" then . else error("a key part gives no text") end] | join(""))}
      end))' "$graph" > /dev/null 2>&1; then
  problem "an observation has a type, a shape, a site or a key that the types of its plugin do not give"
fi

# Every fact of an edge's chain is what the view makes of the observation with its id.
if ! jq -e '
  (.view | map({key: .type, value: .}) | from_entries) as $view |
  (.observations | map({key: (.id | tostring), value: .}) | from_entries) as $byid |
  def fact: . as $o | $view[$o.obs.type] as $row |
    ([$o.obs.fields[] | select(.span == $o.site)] | first) as $f |
    if $row != null and $o.gap == false and $o.ident != null and $f.text == $o.ident.key then
      {id: $o.id, repo: $o.repo, rev: $o.rev, path: $o.path, origin: $o.origin, role: $o.role,
       fact: {kind: $row.kind, ident: {kind: $row.identKind, key: $f.text}, span: $o.site,
         scope: $o.scope}}
    else null end;
  [.edges[] | .chain | (.requirement, .provision, (.via[]?))] |
  all(. as $x | ($x | type) == "object" and
    ($byid[($x.id | tostring)] | . != null and fact == $x))' "$graph" > /dev/null 2>&1; then
  problem "an edge's chain names a fact that the file does not hold, or holds another one"
fi

# graph.md, when it sits beside graph.json: each count line is the length of its array.
md="$(dirname -- "$graph")/graph.md"
if [ -f "$md" ]; then
  expected=$(jq -r '
    (.view | map({key: .type, value: .}) | from_entries) as $view |
    def viewed: . as $o | $view[$o.obs.type] != null and $o.ident != null and
      ([$o.obs.fields[] | select(.span == $o.site)] | first | .text) == $o.ident.key;
    "repositories \(.repos | length)", "plugins \(.plugins | length)", "readings \(.readings)",
    "observations \(.observations | length)", "gaps \([.observations[] | select(.gap)] | length)",
    "unviewed \([.observations[] | select((.gap | not) and (viewed | not))] | length)", "refused \(.refused | length)", "edges \(.edges | length)",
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
