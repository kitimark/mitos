#!/usr/bin/env bash
# check-pstack.sh [--if-changed]
#
# Fails unless .claude/skills/pstack holds exactly the files of upstream's harness/pstack/claude-code
# at the commit that .claude/skills/pstack/PIN.md names, byte for byte and with the same executable
# bits, plus PIN.md itself. It also checks that PIN.md names that subtree's tree hash and plugin
# version. It fetches only the commit and its trees, not the file contents: it compares each local
# file's blob id with the id upstream's tree records.
#
# --if-changed runs the fetch only when the diff of this event touches the vendored folder, read
# from EVENT_NAME, BASE_SHA, HEAD_SHA and BEFORE_SHA as the rules job sets them.
#
# Exit 0: equal. Exit 1: a difference, named on stderr. Exit 2: the check could not run.
set -euo pipefail
export LC_ALL=C
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"
repository=https://github.com/cursor/plugins
source_path=harness/pstack/claude-code
dest=.claude/skills/pstack
pin=$dest/PIN.md

fail() { printf 'check-pstack: %s\n' "$*" >&2; exit 1; }
broken() { printf 'check-pstack: %s\n' "$*" >&2; exit 2; }

if [ "${1:-}" = --if-changed ]; then
  [[ ${HEAD_SHA:-} =~ ^[0-9a-f]{40}$ ]] || broken 'invalid head'
  case ${EVENT_NAME:-} in
    pull_request)
      [[ ${BASE_SHA:-} =~ ^[0-9a-f]{40}$ ]] || broken 'invalid base'
      base=$(git merge-base "$BASE_SHA" "$HEAD_SHA") || exit 2 ;;
    push)
      base=${BEFORE_SHA:-}
      if [[ ! $base =~ ^[0-9a-f]{40}$ || $base == 0000000000000000000000000000000000000000 ]]; then base=; fi ;;
    workflow_dispatch) base= ;;
    *) broken 'invalid event' ;;
  esac
  if [ -n "$base" ]; then
    status=0
    git diff --quiet "$base" "$HEAD_SHA" -- "$dest" || status=$?
    case $status in
      0) echo "check-pstack: $dest unchanged; no upstream fetch"; exit 0 ;;
      1) ;;
      *) broken 'cannot compare vendored changes' ;;
    esac
  fi
elif [ "$#" -ne 0 ]; then
  echo 'usage: check-pstack.sh [--if-changed]' >&2
  exit 2
fi

[ -d "$dest" ] && [ ! -L "$dest" ] && [ ! -L .claude/skills ] || fail "$dest is missing or linked"
[ -f "$pin" ] && [ ! -L "$pin" ] || fail "$pin is missing"
unusual=$(find "$dest" ! -type f ! -type d -print -quit)
[ -z "$unusual" ] || fail "$unusual is not a regular file"

field() { sed -n "s/^$1: //p" "$pin"; }
for name in repository commit version copy; do
  [ "$(grep -c "^$name: " "$pin")" -eq 1 ] || fail "$pin must hold each field once, and $name is not once"
done
[ "$(field repository)" = "$repository" ] || fail "$pin must name repository: $repository"
commit=$(field commit)
[[ $commit =~ ^[0-9a-f]{40}$ ]] || fail "$pin has no 40-character commit"
version=$(field version)
[[ $version =~ ^[0-9A-Za-z.+-]+$ ]] || fail "$pin has no version"
copy=$(field copy)
[[ $copy =~ ^$source_path\ ([0-9a-f]{40})\ $dest$ ]] || fail "$pin must say copy: $source_path <tree> $dest"
tree=${BASH_REMATCH[1]}

work=$(mktemp -d) || broken 'cannot create a temporary directory'
trap 'rm -rf "$work"' EXIT
git init --bare -q "$work/upstream" || broken 'cannot initialize the fetch directory'
git -C "$work/upstream" fetch -q --no-tags --depth=1 --filter=blob:none "$repository" "$commit" \
  || broken "cannot fetch $commit from $repository"
upstream_tree=$(git -C "$work/upstream" rev-parse --verify -q "$commit:$source_path") \
  || fail "upstream $commit has no $source_path"
[ "$upstream_tree" = "$tree" ] || fail "$pin names tree $tree, but upstream $source_path is $upstream_tree"
git -C "$work/upstream" ls-tree -r "$tree" > "$work/tree" || broken 'cannot read the upstream tree'
odd=$(awk -F'\t' '{ split($1, a, " "); if (a[1] != "100644" && a[1] != "100755") { print $2; exit } }' "$work/tree")
[ -z "$odd" ] || fail "upstream $odd is a symlink or a submodule, which this copy cannot hold"
odd=$(cut -f2 "$work/tree" | grep -v '^[A-Za-z0-9._/@+-]*$' | head -n 1) || true
[ -z "$odd" ] || fail "upstream path $odd has a character this check does not compare"
awk -F'\t' '{ split($1, a, " "); print a[1] " " a[3] "\t" $2 }' "$work/tree" | sort > "$work/expected"
upstream_version=$(git -C "$work/upstream" cat-file blob "$tree:plugin.json" 2>/dev/null \
  | sed -n 's/^  "version": "\([^"]*\)",*$/\1/p') || true
[ "$upstream_version" = "$version" ] || fail "$pin names version $version, but upstream plugin.json says ${upstream_version:-nothing}"

(cd "$dest" && find . -type f ! -path ./PIN.md -printf '%P\n') | sort > "$work/paths"
odd=$(grep -v '^[A-Za-z0-9._/@+-]*$' "$work/paths" | head -n 1) || true
[ -z "$odd" ] || fail "$dest/$odd has a character this check does not compare"
sed "s|^|$dest/|" "$work/paths" | git hash-object --no-filters --stdin-paths > "$work/hashes"
while IFS= read -r path; do
  if [ -x "$dest/$path" ]; then echo 100755; else echo 100644; fi
done < "$work/paths" > "$work/modes"
paste -d ' ' "$work/modes" "$work/hashes" | paste -d '\t' - "$work/paths" | sort > "$work/actual"
if ! diff -u "$work/expected" "$work/actual" > "$work/diff"; then
  grep -E '^[-+][0-9]' "$work/diff" | cut -f2 | sort -u | sed "s|^|check-pstack: differs from upstream: $dest/|" >&2
  fail "$dest differs from $source_path at $commit"
fi
printf 'check-pstack: %s files in %s equal %s at %s\n' "$(wc -l < "$work/actual")" "$dest" "$source_path" "$commit"
