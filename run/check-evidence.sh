#!/usr/bin/env bash
# check-evidence.sh <repos.tsv> <clones-dir> <snapshot.jsonl> [<report.json>]
#
# Re-reads every observation of a snapshot that `mitos scan` wrote, with git and no Lean. The snapshot
# pins the commits of repos.tsv, each file that it gives a blob has that blob at its path there, the blob
# is UTF-8, and the bytes of the blob at each field's span are the bytes of the field's text. The ids go on
# from 0, and the counts are those of the first line. Spans are UTF-8 byte offsets and byte lengths (core's
# `Span`).
#
# With the report.json that `scan-report` derived from the snapshot, it also checks what the snapshot leaves
# out. The report has the snapshot's repositories, files with how each ended, types and observations. Each key is the texts of its
# observation, joined as the types say, and each site is the span of the field that the type names. Each
# edge names a rule of the report and one observation for each of its steps, and says of repositories what
# they say.
#
# It compares bytes, never shell strings: a span and a text each go to a file and `cmp -s` compares
# the files, so a text that is the span's with a byte trimmed (a trailing newline or NUL
# included) is a mismatch. Command substitution is never used on a blob, a span or a text.
#
# Exit 0 when at least one field was compared and nothing mismatched, 1 otherwise (malformed JSON
# included), 2 on bad arguments or a missing tool.
set -u

usage() {
  echo "usage: check-evidence.sh <repos.tsv> <clones-dir> <snapshot.jsonl> [<report.json>]" >&2
  exit 2
}
[ "$#" -eq 3 ] || [ "$#" -eq 4 ] || usage
repos=$1
clones=$2
snapshot=$3
report=${4-}
for tool in git jq iconv cmp tail head wc base64 mktemp awk; do
  command -v "$tool" > /dev/null || { echo "check-evidence.sh: needs $tool" >&2; exit 2; }
done
[ -r "$repos" ] || { echo "check-evidence.sh: cannot read $repos" >&2; exit 2; }
[ -d "$clones" ] || { echo "check-evidence.sh: $clones is not a directory" >&2; exit 2; }
[ -r "$snapshot" ] || { echo "check-evidence.sh: cannot read $snapshot" >&2; exit 2; }
[ -z "$report" ] || [ -r "$report" ] || { echo "check-evidence.sh: cannot read $report" >&2; exit 2; }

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

# The first line is the manifest of a snapshot, and it pins what repos.tsv pins.
if ! head -n 1 "$snapshot" | jq -e '(type == "object") and .version == 5 and
  ([.repos, .extractors] | all(type == "array"))' > /dev/null 2>&1; then
  problem "$snapshot is not a snapshot of version 5"
  finish
fi
head -n 1 "$snapshot" | jq -e --argjson commits "$commits_json" \
  '(.repos | map({key: .name, value: .commit}) | from_entries) == $commits' > /dev/null 2>&1 ||
  problem "the snapshot pins other repositories or commits than $repos"

# The counts of the first line, and ids from 0 with no hole.
jq -e -n 'input as $m | reduce inputs as $r ({files: 0, builds: 0, next: 0, ok: true};
    if $r.kind == "build" then .builds += 1
    elif $r.kind == "file" then .files += 1 |
      reduce ($r.found // [])[] as $e (.; .ok = (.ok and $e.id == .next) | .next += 1)
    else .ok = false end) |
  .ok and .files == $m.files and .builds == $m.builds and .next == $m.entries' \
  "$snapshot" > /dev/null 2>&1 ||
  problem "the counts of the snapshot or the ids of its observations are wrong"

# Each file with a blob has that blob at its path, as git lists the pinned commit.
: > "$tmp/trees.jsonl"
for name in "${!commit_of[@]}"; do
  git -C "$clones/$name.git" ls-tree -r -z --full-tree "${commit_of[$name]}" 2> /dev/null |
    jq -c -R -s --arg name "$name" '{($name): (split("\u0000") | map(select(. != "") |
      (index("\t")) as $t | {key: .[$t + 1:], value: (.[:$t] | split(" ")[2])}) | from_entries)}' \
      >> "$tmp/trees.jsonl"
done
if ! jq -s 'add' "$tmp/trees.jsonl" > "$tmp/trees.json" 2> /dev/null ||
  ! jq -e -n --slurpfile trees "$tmp/trees.json" 'all(inputs | select(.kind == "file" and has("blob"));
    . as $f | $trees[0][$f.repo] | has($f.path) and .[$f.path] == $f.blob)' "$snapshot" > /dev/null 2>&1; then
  problem "a file has a blob that its path does not have at the pinned commit"
fi

# One line per field: OK with the pieces to check. One BAD line for a file record that is not one of a
# run: a part is missing or has the wrong type, its repository is not one of repos.tsv, or it holds a path
# or a text that no run reads (a tab or a newline in a path, a NUL in either).
jq -r --argjson commits "$commits_json" '
  def okint: type == "number" and . >= 0 and . == floor and . < 1e15;
  def clean: (contains("\u0000") or contains("\n") or contains("\t")) | not;
  select(.kind == "file" and .end == "read") | . as $f |
  if (.repo | type) == "string" and $commits[.repo] != null and (.path | type) == "string"
    and .path != "" and (.path | clean) and (.role | type) == "string" and (.blob | type) == "string"
    and (.found | type) == "array"
    and (.found | all((.id | okint) and (.type | type) == "string" and (.fields | type) == "array"
      and (.fields | length > 0)
      and (.fields | all((.name | type) == "string" and (.start | okint) and (.len | okint)
        and (.text | type) == "string" and (.text | contains("\u0000") | not)))))
  then .found[] | .id as $i | .fields[] |
    "OK\t\($i)\t\($f.repo)\t\($commits[$f.repo])\t\($f.path | @base64)\t\(.start | floor | tostring)\t\(.len | floor | tostring)\t\(.text | @base64)"
  else "BAD\t\(.found[0].id? // "of a file")" end' "$snapshot" > "$tmp/fields.tsv" 2> "$tmp/jq.err" || {
  problem "jq cannot read the observations of $snapshot: $(head -c 300 "$tmp/jq.err" | tr -c '[:print:]' '?')"
  finish
}

declare -A blob_state # "<repo>/<pathb64>" -> the blob's file, or "bad"
declare -A blob_size  # the blob's file -> its bytes, counted once for all its fields
blobs=0
while IFS=$'\t' read -r tag idx repo rev path_b64 start len text_b64 || [ -n "$tag" ]; do
  if [ "$tag" != OK ]; then
    problem "observation $idx lacks a part, has one of the wrong type, names an unknown repository, or holds a path or text no run reads"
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

nfields=$(jq -n '[inputs | select(.kind == "file") | (.found // [])[].fields | length] | add // 0' \
  "$snapshot" 2> /dev/null) || nfields=unknown
[ "$compared" = "$nfields" ] ||
  problem "$compared fields compared, but the observations of the file hold $nfields"

[ -n "$report" ] || finish

# The report has the files and the observations of the snapshot, in order, and the types of its extractors.
if ! jq -r --argjson commits "$commits_json" 'select(.kind == "file" and .end == "read") |
    ([.extractor, .repo, $commits[.repo], .path, .role] | tojson) as $file | .found[] |
    "\(.id) \($file) \(.type) \([.fields[] | [.name, .start, .len, .text]] | tojson)"' \
    "$snapshot" > "$tmp/rows.snapshot" 2> /dev/null ||
  ! jq -r '.observations[] | "\(.id) \([.origin.extractor.name, .repo, .rev, .path, .role] | tojson) \(.obs.type) \(
    [.obs.fields[] | [.name, .span.start, .span.len, .text]] | tojson)"' "$report" > "$tmp/rows.report" 2> /dev/null ||
  ! cmp -s "$tmp/rows.snapshot" "$tmp/rows.report"; then
  problem "the observations of the report are not those of the snapshot"
fi
jq -r 'select(.kind == "file") | [.end, .extractor, .repo, .path, (.found // [] | length)] | tojson' \
  "$snapshot" 2> /dev/null | LC_ALL=C sort > "$tmp/files.snapshot"
jq -r '(.files[] | [(.ends | keys[0]), .plugin, .repo, .path, (.ends.read.observations // 0)]),
  (.skipped[] | ["skipped", .plugin, .repo, .path, 0]), (.excluded[] | ["excluded", .plugin, .repo, .path, 0]) | tojson' \
  "$report" 2> /dev/null | LC_ALL=C sort > "$tmp/files.report"
if [ ! -s "$tmp/files.report" ] || ! cmp -s "$tmp/files.snapshot" "$tmp/files.report"; then
  problem "the files of the report are not those of the snapshot"
fi
jq -e --slurpfile report "$report" '($report | length) == 1 and .repos == $report[0].repos and
  ([.repos[].unnamed] | add) == $report[0].notUtf8Paths' <(head -n 1 "$snapshot") > /dev/null 2>&1 ||
  problem "the repositories of the report are not those of the snapshot"
head -n 1 "$snapshot" | jq -S '[.extractors[] | {name, inputs, types: [.types[] | {name, scope, site,
  gap: .unsupported, shapes: [.shapes[] | {fields, key: (if .key == null then null else {kind: .key.kind,
    parts: [.key.parts[] | if .kind == "text" then {lit: {text}} else {field: {name}} end]} end)}]}]}]' \
  > "$tmp/types.snapshot" 2> /dev/null
jq -S '.plugins' "$report" > "$tmp/types.report" 2> /dev/null
cmp -s "$tmp/types.snapshot" "$tmp/types.report" ||
  problem "the types of the report are not those of the snapshot"

# Each part that the checks below read.
if ! jq -e '(type == "object") and
  ([.repos, .observations, .edges, .unresolved, .plugins, .rules, .files, .skipped, .excluded] |
    all(type == "array"))' "$report" > /dev/null 2>&1; then
  problem "$report is not a report of scan-report"
  finish
fi

# Every key is built from the texts of its observation, by the types that the report lists for the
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
      end))' "$report" > /dev/null 2>&1; then
  problem "an observation has a type, a shape, a site or a key that the types of its plugin do not give"
fi

# An edge names its observations by id, so each id stands for one.
if ! jq -e '[.observations[].id] | length == (unique | length)' "$report" > /dev/null 2>&1; then
  problem "two observations have the same id"
fi

# Every edge names a rule of the report and one observation for each of its steps, which is no gap, has a
# key and is of a type that the step takes. The edge leads from the repository, key and scope of the
# first to the repository of the last through those between, and assumes each of their
# origins once.
if ! jq -e '
  (.rules | map({key: ([.name, .param] | tojson), value: .steps}) | from_entries) as $rules |
  (.observations | map({key: (.id | tostring), value: .}) | from_entries) as $byid |
  .edges | all(. as $e |
    $rules[[$e.key.rule, $e.key.param] | tojson] as $steps |
    [$e.key.support[] | $byid[tostring]] as $c |
    $steps != null and ($c | length) >= 2 and ($c | length) == ($steps | length) and
    ([$c, $steps] | transpose | all(. as [$o, $types] | $o != null and $o.gap == false and
      $o.ident != null and ($types | index([$o.obs.type])) != null)) and
    $e.requiringRepo == $c[0].repo and $e.ident == $c[0].ident and $e.scope == $c[0].scope and
    $e.providingRepo == $c[-1].repo and $e.through == [$c[1:-1][].repo] and
    ($e.assumes | sort) == ([$c[].origin] | unique))' "$report" > /dev/null 2>&1; then
  problem "an edge names a rule or an observation that the file does not hold, or says what they do not"
fi

# report.md, when it sits beside report.json: each count line is the length of its array.
md="$(dirname -- "$report")/report.md"
if [ -f "$md" ]; then
  expected=$(jq -r '
    ([.rules[].steps[][] | {key: ., value: true}] | from_entries) as $read |
    ([.unresolved[] | {key: tostring, value: true}] | from_entries) as $open |
    def used: .gap or ($read[.obs.type] and .ident != null) or $open[.id | tostring];
    "repositories \(.repos | length)", "plugins \(.plugins | length)",
    "observations \(.observations | length)", "gaps \([.observations[] | select(.gap)] | length)",
    "unused \([.observations[] | select(used | not)] | length)", "edges \(.edges | length)",
    "unresolved \(.unresolved | length)", "files \(.files | length)",
    "skipped \(.skipped | length)", "excluded \(.excluded | length)", "notUtf8 \(.notUtf8Paths)", "pinned \(.pinned | length)",
    "pairs \(.pinnedPairs | length)"' "$report" 2> /dev/null) || expected=
  if [ -z "$expected" ]; then
    problem "report.json lacks a count that report.md prints"
  else
    while read -r label want; do
      got=$(awk -v l="$label" '$1 == l ":" && NF == 2 { print $2; exit }' "$md")
      [ "$got" = "$want" ] || problem "report.md says $label: ${got:-nothing}, report.json has $want"
    done <<< "$expected"
  fi
fi

finish
