#!/usr/bin/env bash
set -u

here=$(cd "$(dirname "$0")" && pwd)
root=${PLAN_TASKS_ROOT:-$(cd "$here/../.." && pwd)}
pending_rel=.claude/scripts/plan-tasks.pending

linked_rows() {
  local f
  for f in "$1"/plan/*.md; do
    [ -f "$f" ] || continue
    awk '
      /^\|/ {
        line = $0
        if (!intable) {
          intable = 1
          last = line
          sub(/[ \t]*\|[ \t]*$/, "", last)
          sub(/^.*\|[ \t]*/, "", last)
          isplan = (last == "Issue")
          next
        }
        if (!isplan || line ~ /^\|[ \t]*-/) next
        id = line
        sub(/^\|[ \t]*/, "", id)
        sub(/[ \t]*\|.*$/, "", id)
        cell = line
        sub(/[ \t]*\|[ \t]*$/, "", cell)
        sub(/^.*\|/, "", cell)
        if (cell ~ /\]\(https:\/\/github\.com\/[^)]*\/issues\/[0-9]+\)/) print id
        next
      }
      { intable = 0 }
    ' "$f"
  done
}

design_block() {
  awk '
    /^## / { indesign = ($0 == "## Design"); next }
    indesign && $0 !~ /^[ \t]*$/ {
      gsub(/[ \t]+/, " ")
      sub(/^ /, "")
      sub(/ $/, "")
      print
    }
  ' "$1"
}

valid_file() {
  local template=$1 file=$2 extra
  grep -qE '^Design: n/a \(.+\)[[:space:]]*$' "$file" && return 0
  extra=$(design_block "$file" | grep -vxFf <(design_block "$template"))
  [ -n "$extra" ]
}

row_valid() {
  local template=$1 tree=$2 id=$3 f
  for f in "$tree/tasks/$id".md "$tree/tasks/$id"-*.md; do
    [ -f "$f" ] || continue
    valid_file "$template" "$f" && return 0
  done
  return 1
}

check() {
  local tree=$1 template=$1/tasks/TEMPLATE.md id bad=0 line
  local -a rows=() pending=()
  [ -f "$template" ] || { echo "$tree/tasks/TEMPLATE.md is missing"; return 1; }
  mapfile -t rows < <(linked_rows "$tree")
  if [ -f "$tree/$pending_rel" ]; then
    while IFS= read -r line; do
      line=${line%%#*}
      line=${line//[[:space:]]/}
      [ -n "$line" ] && pending+=("$line")
    done <"$tree/$pending_rel"
  fi
  [ "${#rows[@]}" -gt 0 ] || { echo "no plan row with an issue link was found"; return 1; }

  for id in "${rows[@]}"; do
    if ! [[ $id =~ ^P[0-9]+-[0-9]+[a-z]?$ ]]; then
      echo "row '$id' has an issue link but no task id of the form P<phase>-<nnn>"
      bad=1
    fi
  done
  if [ "${#pending[@]}" -gt 0 ]; then
    while IFS= read -r id; do
      echo "$id is listed twice in $pending_rel"
      bad=1
    done < <(printf '%s\n' "${pending[@]}" | sort | uniq -d)
  fi

  for id in "${rows[@]}"; do
    if [ "${#pending[@]}" -gt 0 ] && printf '%s\n' "${pending[@]}" | grep -qxF "$id"; then
      if row_valid "$template" "$tree" "$id"; then
        echo "$id has a task file with a design now: remove it from $pending_rel"
        bad=1
      fi
    elif ! row_valid "$template" "$tree" "$id"; then
      echo "$id links an issue but has no tasks/$id-*.md with a Design block or 'Design: n/a (<reason>)'"
      bad=1
    fi
  done
  for id in ${pending[@]+"${pending[@]}"}; do
    printf '%s\n' "${rows[@]}" | grep -qxF "$id" || {
      echo "$id is in $pending_rel but is no plan row with an issue link: remove it"
      bad=1
    }
  done
  return "$bad"
}

growth() {
  local tree=$1 base id
  local -a old=()
  base=$(git -C "$tree" merge-base origin/main HEAD 2>/dev/null) || {
    echo "skip the growth check: no origin/main to compare with" >&2
    return 0
  }
  if ! git -C "$tree" cat-file -e "$base:$pending_rel" 2>/dev/null; then
    echo "skip the growth check: $pending_rel is not in the merge base" >&2
    return 0
  fi
  mapfile -t old < <(git -C "$tree" show "$base:$pending_rel" | sed 's/#.*//; s/[[:space:]]//g' | grep .)
  [ -f "$tree/$pending_rel" ] || return 0
  while IFS= read -r id; do
    printf '%s\n' "${old[@]}" | grep -qxF "$id" || echo "$id was added to $pending_rel after the merge base: write its task file instead"
  done < <(sed 's/#.*//; s/[[:space:]]//g' "$tree/$pending_rel" | grep .)
}

touches_field() {
  awk '
    /^touches:/ { on = 1; print; next }
    on && /^[ \t]+[^ \t]/ { print; next }
    { on = 0 }
  ' "$1"
}

library_value() {
  LC_ALL=C awk '
    {
      sub(/\r$/, "")
      line = $0
      sub(/^ ? ? ?/, "", line)
      if (match(line, /^(```+|~~~+)/)) {
        mark = substr(line, 1, 1)
        size = RLENGTH
        tail = substr(line, size + 1)
        if (fence == "" && (mark == "~" || tail !~ /`/)) {
          fence = mark
          width = size
          on = 0
          next
        }
        if (fence == mark && size >= width && tail ~ /^[ \t]*$/) {
          fence = ""
          next
        }
      }
      if (fence != "") next
      if (/^## /) { indesign = ($0 == "## Design"); on = 0; next }
      if (!indesign) next
      gsub(/\302\205|\302\240|\341\232\200|\342\200[\200-\212]|\342\200\257|\342\201\237|\343\200\200/, " ")
      if (on && (/^[[:space:]]*$/ || /^[^ \t*+-][^:]*:/)) on = 0
      if (/^library:/) { on = 1; sub(/^library:/, "") }
      if (on) {
        gsub(/[[:space:]]+/, " ")
        sub(/^ /, "")
        sub(/ $/, "")
        if ($0 != "") print
      }
    }
  ' "$1"
}

library_files() (
  local tree=$1 base f
  if base=$(git -C "$tree" merge-base origin/main HEAD 2>/dev/null); then
    {
      git -C "$tree" diff -z --name-only --no-renames --diff-filter=d "$base" -- ':(glob)tasks/*.md'
      git -C "$tree" ls-files -z --others --exclude-standard -- ':(glob)tasks/*.md'
    } | sort -zu
  else
    echo "no merge base with origin/main: the library check reads every task file" >&2
    shopt -s dotglob
    for f in "$tree"/tasks/*.md; do
      [ -f "$f" ] && printf 'tasks/%s\0' "${f##*/}"
    done
  fi
)

library_field() {
  local tree=$1 f
  while IFS= read -r -d '' f; do
    [ "$f" = tasks/TEMPLATE.md ] && continue
    [ -f "$tree/$f" ] || {
      echo "$f is a changed task path but not a file the library check can read"
      continue
    }
    grep -qE '^Design: n/a \(.+\)[[:space:]]*$' "$tree/$f" && continue
    touches_field "$tree/$f" | grep -qF '.lean' || continue
    library_value "$tree/$f" | grep -vxFf <(library_value "$tree/tasks/TEMPLATE.md") | grep -q . ||
      echo "$f touches a Lean file but its Design block has no filled 'library:' line (docs/process.md, Libraries)"
  done < <(library_files "$tree")
}

problems() {
  local out
  out=$(check "$1"; growth "$1"; library_field "$1")
  [ -z "$out" ] || { echo "$out"; return 1; }
}

if [ -n "${PLAN_TASKS_ROOT:-}" ]; then
  problems "$root"
  exit $?
fi

failed=0
if out=$(problems "$root"); then
  echo "ok   the tree: every linked row has a design or is pending"
else
  echo "FAIL the tree"
  echo "$out"
  failed=1
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
t=$work/t

fresh() {
  rm -rf "$t"
  mkdir -p "$t/plan" "$t/tasks" "$t/.claude/scripts"
  cp "$root/tasks/TEMPLATE.md" "$t/tasks/TEMPLATE.md"
  cat >"$t/plan/phase-9.md" <<'PLAN'
# Phase 9

| # | Task | Kind | Issue |
|---|---|---|---|
| P9-001 | A task with `a | b` in it | impl | [#1](https://github.com/o/r/issues/1) |
| P9-002 | Landed | impl | none, landed in [#2](https://github.com/o/r/pull/2) |
| P9-003 | Another | impl | [#3](https://github.com/o/r/issues/3) |

| Wave | Runs at once | Waits for |
|---|---|---|
| P9-004 | x | [#4](https://github.com/o/r/issues/4) |
PLAN
  printf '# tasks/P9-001-a.md\n\n## Design\nA real design.\n\n## Done when\n' >"$t/tasks/P9-001-a.md"
  printf '# tasks/P9-003-b.md\n\ngoal: x\nDesign: n/a (a script with no design choice)\n' >"$t/tasks/P9-003-b.md"
  : >"$t/$pending_rel"
}

expect() {
  local name=$1 want=$2 out
  if out=$(problems "$t" 2>/dev/null); then
    if [ "$want" = ok ]; then echo "ok   $name"; else echo "FAIL $name was accepted"; failed=1; fi
  elif [ "$want" = fail ]; then
    echo "ok   $name rejected: $(echo "$out" | head -1)"
  else
    echo "FAIL $name was rejected"
    echo "$out"
    failed=1
  fi
}

fresh
expect "valid design and n/a reason" ok

fresh
rm "$t/tasks/P9-001-a.md"
expect "a linked row with no file" fail

fresh
printf '# t\n\n## Design\n\n## Done when\n' >"$t/tasks/P9-001-a.md"
expect "an empty Design block" fail

fresh
sed -n '/^## Design$/,/^## Done when$/p' "$t/tasks/TEMPLATE.md" | sed '$d' >"$t/tasks/P9-001-a.md"
expect "the template's Design block unfilled" fail

fresh
sed -n '/^## Design$/,/^## Done when$/p' "$t/tasks/TEMPLATE.md" | sed '$d; 1!s/$/ /; s/^\(types:\)/\1\t/' >"$t/tasks/P9-001-a.md"
expect "the template's Design block with stray blanks" fail

fresh
printf 'Design: n/a ()\n' >"$t/tasks/P9-003-b.md"
expect "an n/a with no reason" fail

base() {
  git -C "$t" init -q
  git -C "$t" add -A
  git -C "$t" -c user.name=t -c user.email=t@t -c commit.gpgsign=false commit -q -m base
  git -C "$t" update-ref refs/remotes/origin/main HEAD
}

fresh
echo P9-001 >"$t/$pending_rel"
rm "$t/tasks/P9-001-a.md"
base
expect "an unchanged list" ok

fresh
rm "$t/tasks/P9-001-a.md"
base
echo P9-001 >"$t/$pending_rel"
expect "a row added to the list after the base" fail

fresh
echo P9-001 >"$t/$pending_rel"
rm "$t/tasks/P9-001-a.md"
base
: >"$t/$pending_rel"
printf '# t\n\n## Design\nA design.\n' >"$t/tasks/P9-001-a.md"
expect "a listed row removed from the list with its file written" ok

fresh
echo P9-001 >"$t/$pending_rel"
expect "a listed row that gained a valid file" fail

fresh
rm "$t/tasks/P9-001-a.md"
echo 'P9-001  # waits' >"$t/$pending_rel"
expect "a listed row with no file" ok

fresh
printf '# t\n\n## Design\n\n' >"$t/tasks/P9-001-a.md"
echo P9-001 >"$t/$pending_rel"
expect "a listed row with an empty Design" ok

fresh
echo P9-007 >"$t/$pending_rel"
expect "a listed id that is no row" fail

fresh
echo P9-002 >"$t/$pending_rel"
expect "a listed id whose row has no issue link" fail

fresh
echo P9-004 >"$t/$pending_rel"
expect "a listed id from a table without an Issue column" fail

fresh
printf 'P9-001\nP9-001\n' >"$t/$pending_rel"
expect "a duplicate listing" fail

fresh
mv "$t/tasks/P9-003-b.md" "$t/tasks/P9-0030-b.md"
expect "a file of another id with the same prefix" fail

fresh
cat >"$t/plan/track-x.md" <<'PLAN'
# Track X

| # | Task | Kind | Issue |
|---|---|---|---|
| P9-010 | A row outside a phase file | impl | [#10](https://github.com/o/r/issues/10) |
PLAN
expect "a linked row in a non-phase plan file with no file" fail

fresh
cat >"$t/plan/track-x.md" <<'PLAN'
# Track X

| # | Task | Kind | Issue |
|---|---|---|---|
| P9-010 | A row outside a phase file | impl | [#10](https://github.com/o/r/issues/10) |
PLAN
printf '# tasks/P9-010-x.md\n\n## Design\nA real design.\n\n## Done when\n' >"$t/tasks/P9-010-x.md"
expect "a linked row in a non-phase plan file with a valid file" ok

commit() {
  git -C "$t" add -A
  git -C "$t" -c user.name=t -c user.email=t@t -c commit.gpgsign=false commit -q -m "$1"
}

lean_task() {
  local file=$t/tasks/$1 library=$2
  printf '# tasks/%s\n\nphase: 9\ntouches: core/Mitos/Impl/X.lean, ops/runs/\n\n## Design\ndepth: build\n' "$1" >"$file"
  [ -z "$library" ] || printf '%s\n' "$library" >>"$file"
  printf 'fixtures: one\n\n## Done when\n' >>"$file"
}

fresh
base
lean_task P9-020-lean.md 'library: Mathlib.Data.List.Nodup for List.Nodup; no own lemma'
expect "a new Lean task with a filled library line, not committed" ok

fresh
base
lean_task P9-020-lean.md ''
expect "a new Lean task with no library line, not committed" fail

fresh
base
lean_task P9-020-lean.md ''
commit "add a task"
expect "a new Lean task with no library line, committed" fail

fresh
base
lean_task P9-020-lean.md 'library:   '
expect "a Lean task with an empty library line" fail

fresh
base
lean_task P9-020-lean.md "$(sed -n '/^library:/,/^fixtures:/p' "$t/tasks/TEMPLATE.md" | sed '$d')"
expect "a Lean task with the template's library field unfilled" fail

fresh
lean_task P9-020-lean.md ''
base
expect "a Lean task from before the merge base" ok

fresh
lean_task P9-020-lean.md ''
base
echo 'An edit.' >>"$t/tasks/P9-020-lean.md"
expect "a Lean task from before the merge base that the change edits" fail

fresh
lean_task P9-020-lean.md ''
base
git -C "$t" update-ref -d refs/remotes/origin/main
expect "with no origin/main, a Lean task from before the base is read" fail

fresh
base
printf '# tasks/P9-021-docs.md\n\ntouches: docs/process.md, ops/runs/\n\n## Design\ndepth: build\n' >"$t/tasks/P9-021-docs.md"
expect "a new task that touches no Lean file" ok

fresh
base
printf '# tasks/P9-022-script.md\n\ntouches: gate/X.lean\nDesign: n/a (a script with no design choice)\n' >"$t/tasks/P9-022-script.md"
expect "a new Lean task with Design: n/a and a reason" ok

fresh
base
lean_task P9-020-lean.md 'library: none applies: the file adds a CLI verb, and no library has one'
expect "a new Lean task whose library line says none applies, with a reason" ok

fresh
base
lean_task P9-020-lean.md "$(printf 'library:\n- Mathlib.Data.List.Nodup: List.Nodup\n- no own lemma')"
expect "a new Lean task whose library field is a list under the key" ok

fresh
base
lean_task P9-020-lean.md $'```markdown\nlibrary: not a field\n```'
expect "a library line inside a code fence is not a field" fail

fresh
base
lean_task P9-020-lean.md $'~~~markdown\nlibrary: not a field\n~~~\nlibrary: Mathlib.Data.List.Nodup'
expect "a real library line after a code fence is read" ok

fresh
base
lean_task P9-020-lean.md $'library:\nfixtures-x: next value'
expect "a hyphenated new key ends the library field" fail

fresh
base
lean_task P9-020-lean.md $'library:\nstep2: next value'
expect "a numbered new key ends the library field" fail

fresh
base
lean_task P9-020-lean.md $'library:\r'
expect "a carriage return is not a library choice" fail

fresh
base
lean_task P9-020-lean.md $'library: \302\240\302\240'
expect "non-breaking spaces are not a library choice" fail

fresh
base
lean_task P9-020-lean.md $'library:\n\302\205\nnot part of the field'
expect "a Unicode-only blank line ends a multiline value" fail

fresh
base
lean_task .P9-020-lean.md ''
expect "a changed dotfile task is read" fail

fresh
lean_task .P9-020-lean.md ''
base
git -C "$t" update-ref -d refs/remotes/origin/main
expect "with no origin/main, a dotfile task is read" fail

fresh
base
printf '# tasks/P9-023-wrap.md\n\ntouches: docs/process.md, ops/runs/,\n  core/Mitos/Impl/Y.lean\n\n## Design\ndepth: build\n' >"$t/tasks/P9-023-wrap.md"
expect "a new Lean task whose touches line wraps before the Lean file" fail

fresh
lean_task P9-020-lean.md ''
base
git -C "$t" mv tasks/P9-020-lean.md tasks/P9-020-renamed.md
echo 'An edit.' >>"$t/tasks/P9-020-renamed.md"
expect "a Lean task from before the base, renamed and edited" fail

fresh
base
mkdir -p "$t/tasks/P9-024"
lean_task P9-024/NOTES.md ''
expect "a note in a folder under tasks/ is not a task file" ok

umlaut=$'P9-025-\303\274.md'
quote='P9-026-a"b.md'

fresh
base
lean_task "$umlaut" ''
expect "a new Lean task with a non-ASCII name and no library line, not committed" fail

fresh
base
lean_task "$umlaut" ''
commit "add a task"
expect "a new Lean task with a non-ASCII name and no library line, committed" fail

fresh
base
lean_task "$umlaut" 'library: Mathlib.Data.List.Nodup for List.Nodup'
expect "a new Lean task with a non-ASCII name and a filled library line" ok

fresh
base
lean_task "$quote" ''
expect "a new Lean task with a quote in its name and no library line, not committed" fail

fresh
base
lean_task "$quote" ''
commit "add a task"
expect "a new Lean task with a quote in its name and no library line, committed" fail

fresh
base
lean_task "$quote" 'library: Mathlib.Data.List.Nodup for List.Nodup'
commit "add a task"
expect "a new Lean task with a quote in its name and a filled library line" ok

fresh
base
ln -s P9-027-gone.md "$t/tasks/P9-027-link.md"
expect "a changed task path that is no file, such as a dangling link" fail

exit "$failed"
