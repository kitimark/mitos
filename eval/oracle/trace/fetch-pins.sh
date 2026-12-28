#!/usr/bin/env bash
# Fetches each file of the pins.tsv of each fixture given at its pinned commit into <fixture>/repos/,
# which Git ignores. The fixture defaults to testdata/kubernetes. A file already there with the pinned
# blob is kept, so a second run needs no network. One run makes one shallow clone for each repository
# and commit of all its fixtures, and fetches the files that are missing in one batch. README.md, "The
# Kubernetes probe", is the contract.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
fixtures=("$@")
[ "${#fixtures[@]}" -gt 0 ] || fixtures=("$here/testdata/kubernetes")
attempts=3
delay=${FETCH_RETRY_DELAY:-5}
die() { echo "fetch-pins: $1" >&2; exit 1; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export GIT_TERMINAL_PROMPT=0

# The pins whose file is missing or holds other bytes, in the order of the fixtures and their rows.
: > "$tmp/rows"
for fixture in "${fixtures[@]}"; do
  while IFS=$'\t' read -r repository url commit path blob _; do
    case $repository in \#*) continue ;; esac
    file=$fixture/repos/$repository/$path
    if [ -f "$file" ] && [ "$(git hash-object --no-filters "$file")" = "$blob" ]; then
      continue
    fi
    printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$url" "$commit" "$repository" "$path" "$blob" "$file" >> "$tmp/rows"
  done < "$fixture/pins.tsv"
done

# One clone for each repository and commit, in the order of their first row.
cut -f1,2 "$tmp/rows" | awk '!seen[$0]++' > "$tmp/versions"
k=0
while IFS=$'\t' read -r url commit; do
  k=$((k + 1))
  clone=$tmp/clone-$k
  git init -q "$clone" && git -C "$clone" remote add origin "$url"
  n=1
  until git -C "$clone" fetch -q --depth 1 --no-tags --filter=blob:none origin "$commit" < /dev/null; do
    [ "$n" -lt "$attempts" ] || die "cannot fetch $url at $commit after $attempts attempts"
    sleep $((delay * n))
    n=$((n + 1))
  done
  awk -F'\t' -v u="$url" -v c="$commit" '$1 == u && $2 == c' "$tmp/rows" > "$tmp/group"
  blobs=()
  while IFS=$'\t' read -r _ _ _ path blob _; do
    got=$(git -C "$clone" rev-parse -q --verify "$commit:$path" < /dev/null) || die "$url has no $path at $commit"
    [ "$got" = "$blob" ] || die "$url has blob $got for $path at $commit, and pins.tsv has $blob"
    blobs+=("$blob")
  done < "$tmp/group"
  # Every blob of this commit in one round trip. Where the server refuses that, cat-file below fetches
  # each blob it lacks by itself, as the clone's promisor remote allows.
  git -C "$clone" fetch -q --no-tags --no-write-fetch-head --filter=blob:none origin "${blobs[@]}" < /dev/null 2> /dev/null || true
  while IFS=$'\t' read -r _ _ repository path blob file; do
    git -C "$clone" cat-file blob "$blob" > "$tmp/file" < /dev/null || die "cannot fetch $path from $url"
    mkdir -p "$(dirname "$file")"
    mv "$tmp/file" "$file"
    echo "fetched $repository/$path"
  done < "$tmp/group"
done < "$tmp/versions"
