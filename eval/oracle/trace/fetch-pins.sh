#!/usr/bin/env bash
# Fetches each file of a fixture's pins.tsv at its pinned commit into <fixture>/repos/, which Git
# ignores. The fixture defaults to testdata/kubernetes. A file already there with the pinned blob is
# kept, so a second run needs no network. README.md, "The Kubernetes probe", is the contract.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
fixture=${1:-$here/testdata/kubernetes}
attempts=3
delay=${FETCH_RETRY_DELAY:-5}
die() { echo "fetch-pins: $1" >&2; exit 1; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export GIT_TERMINAL_PROMPT=0

while IFS=$'\t' read -r repository url commit path blob _; do
  case $repository in \#*) continue ;; esac
  file=$fixture/repos/$repository/$path
  if [ -f "$file" ] && [ "$(git hash-object --no-filters "$file")" = "$blob" ]; then
    continue
  fi
  clone=$tmp/$repository-$commit
  if [ ! -d "$clone" ]; then
    git init -q "$clone"
    git -C "$clone" remote add origin "$url"
    n=1
    until git -C "$clone" fetch -q --depth 1 --no-tags --filter=blob:none origin "$commit" < /dev/null; do
      [ "$n" -lt "$attempts" ] || die "cannot fetch $url at $commit after $attempts attempts"
      sleep $((delay * n))
      n=$((n + 1))
    done
  fi
  got=$(git -C "$clone" rev-parse -q --verify "$commit:$path" < /dev/null) || die "$url has no $path at $commit"
  [ "$got" = "$blob" ] || die "$url has blob $got for $path at $commit, and pins.tsv has $blob"
  git -C "$clone" cat-file blob "$got" > "$tmp/file" < /dev/null || die "cannot fetch $path from $url"
  mkdir -p "$(dirname "$file")"
  mv "$tmp/file" "$file"
  echo "fetched $repository/$path"
done < "$fixture/pins.tsv"
