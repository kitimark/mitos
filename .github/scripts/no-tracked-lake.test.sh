#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
script=$root/.github/scripts/no-tracked-lake.sh

fail() { printf 'FAIL %s\n' "$*" >&2; exit 1; }
ok() { printf 'ok   %s\n' "$*"; }

[ -x "$script" ] || fail "no-tracked-lake.sh is not executable"

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

run_check() {
  status=0
  "$script" "$@" >"$work/out" 2>"$work/err" || status=$?
}

expect_clean() {
  local label=$1
  shift
  run_check "$@"
  [ "$status" -eq 0 ] || { cat "$work/out" "$work/err" >&2; fail "$label exited $status"; }
  [ ! -s "$work/err" ] || { cat "$work/err" >&2; fail "$label named a tracked path"; }
  ok "$label"
}

expect_tracked() {
  local path=$1 label=$2
  git -C "$repo" ls-files --error-unmatch -- "$path" >/dev/null \
    || fail "$label: git does not track $path"
  run_check "$repo"
  [ "$status" -ne 0 ] || fail "$label exited 0"
  grep -Fxq "$path" "$work/err" || { cat "$work/err" >&2; fail "$label did not name $path"; }
  ok "$label"
}

expect_clean "this checkout"
expect_clean "this checkout, named" "$root"

repo=$work/repo
mkdir -p "$repo/not.lake" "$repo/pkg/.lake-cache" "$repo/foo/bar" "$repo/.Lake"
git -C "$repo" init -q -b main
git -C "$repo" config user.email 'lake-check@invalid'
git -C "$repo" config user.name 'lake-check'
printf '.lake/\n' >"$repo/.gitignore"
printf 'readme\n' >"$repo/README"
printf 'x\n' >"$repo/not.lake/x"
printf 'x\n' >"$repo/pkg/.lake-cache/x"
printf 'x\n' >"$repo/.lakefile"
printf 'x\n' >"$repo/foo/bar/readme"
printf 'x\n' >"$repo/.Lake/x"
git -C "$repo" add -- .gitignore README not.lake pkg .lakefile foo .Lake
git -C "$repo" ls-files --error-unmatch -- .lakefile not.lake/x pkg/.lake-cache/x \
  foo/bar/readme .Lake/x >/dev/null
git -C "$repo" commit -qm 'clean names'
expect_clean "names other than a .lake component stay allowed" "$repo"

index_mode() {
  git -C "$repo" ls-files -s -- "$1" | awk '{print $1; exit}'
}

drop_tracked() {
  git -C "$repo" rm -q --cached -- "$1"
  git -C "$repo" commit -qm "drop $1"
  rm -f "$repo/$1"
}

refuse_blob() {
  local path=$1 dir
  dir=$(dirname "$path")
  [ "$dir" = . ] || mkdir -p "$repo/$dir"
  printf 'x\n' >"$repo/$path"
  git -C "$repo" check-ignore -q -- "$path" && fail "gitignore ignored the file $path"
  git -C "$repo" add -- "$path"
  [ "$(index_mode "$path")" = 100644 ] || fail "$path was not stored as a regular file"
  git -C "$repo" commit -qm "blob $path"
  expect_tracked "$path" "a tracked regular file $path fails the check"
  drop_tracked "$path"
}

refuse_symlink() {
  local path=$1 dir
  dir=$(dirname "$path")
  [ "$dir" = . ] || mkdir -p "$repo/$dir"
  ln -s poison "$repo/$path"
  git -C "$repo" check-ignore -q -- "$path" && fail "gitignore ignored the symlink $path"
  git -C "$repo" add -- "$path"
  [ "$(index_mode "$path")" = 120000 ] || fail "$path was not stored as a symlink"
  git -C "$repo" commit -qm "symlink $path"
  expect_tracked "$path" "a tracked symlink $path fails the check"
  drop_tracked "$path"
}

refuse_gitlink() {
  local path=$1 rev
  rev=$(git -C "$repo" rev-parse HEAD)
  git -C "$repo" update-index --add --cacheinfo "160000,$rev,$path"
  [ "$(index_mode "$path")" = 160000 ] || fail "$path was not stored as a gitlink"
  git -C "$repo" commit -qm "gitlink $path"
  expect_tracked "$path" "a tracked gitlink $path fails the check"
  drop_tracked "$path"
}

refuse_blob .lake
refuse_blob foo/bar/.lake
refuse_symlink .lake
refuse_symlink foo/bar/.lake
refuse_gitlink .lake
refuse_gitlink foo/bar/.lake

mkdir -p "$repo/.lake"
printf 'poison\n' >"$repo/.lake/poison.txt"
git -C "$repo" check-ignore -q -- .lake/poison.txt \
  || fail "gitignore did not ignore .lake/poison.txt"
expect_clean "an untracked file under .lake/ stays allowed" "$repo"
git -C "$repo" add -f -- .lake/poison.txt
git -C "$repo" commit -qm 'track poison'
expect_tracked ".lake/poison.txt" "a force-added file under .lake/ fails the check"

git -C "$repo" rm -q --cached -- .lake/poison.txt
git -C "$repo" commit -qm 'untrack poison'
expect_clean "dropping the tracked .lake file clears the check" "$repo"

mkdir -p "$repo/core/.lake/packages/mathlib"
printf 'evil\n' >"$repo/core/.lake/packages/mathlib/MitosEvil.lean"
git -C "$repo" check-ignore -q -- core/.lake/packages/mathlib/MitosEvil.lean \
  || fail "gitignore did not ignore core/.lake/packages/mathlib/MitosEvil.lean"
git -C "$repo" add -f -- core/.lake/packages/mathlib/MitosEvil.lean
git -C "$repo" commit -qm 'nested package file'
expect_tracked "core/.lake/packages/mathlib/MitosEvil.lean" \
  "a force-added file under core/.lake/packages fails the check"

git -C "$repo" rm -q -r --cached -- core
git -C "$repo" commit -qm 'untrack nested package file'
mkdir -p "$repo/a/b/.lake/c"
printf 'deep\n' >"$repo/a/b/.lake/c/d e.txt"
git -C "$repo" check-ignore -q -- "a/b/.lake/c/d e.txt" \
  || fail "gitignore did not ignore a/b/.lake/c/d e.txt"
git -C "$repo" add -f -- "a/b/.lake/c/d e.txt"
git -C "$repo" commit -qm 'deep file'
expect_tracked "a/b/.lake/c/d e.txt" \
  "a force-added file under a nested .lake directory fails the check"
