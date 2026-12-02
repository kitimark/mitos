#!/usr/bin/env bash
set -eu

[ "$#" = 6 ] || exit 2
gate=$1 repo=$2 number=$3 head=$4 main=$5 dir=$6
[[ $repo =~ ^[a-zA-Z0-9_-]+/[a-zA-Z0-9_.-]+$ && $repo != */. && $repo != */.. &&
  $number =~ ^[1-9][0-9]{0,6}$ && $head =~ ^[0-9a-f]{40}$ && $main =~ ^[0-9a-f]{40}$ ]] || exit 2

read_into() {
  local name=$1
  shift
  if gh api "$@" >"$dir/$name.part"; then
    mv -- "$dir/$name.part" "$dir/$name.json"
  else
    rm -f -- "$dir/$name.part"
    return 1
  fi
}

pull="repos/$repo/pulls/$number"
read_into "review-before-$number" "$pull"
read_into "review-compare-$number" "repos/$repo/compare/$main...$head" &
comparison=$!
if ! read_into "review-files-$number" "$pull/files?per_page=100" --paginate --slurp ||
   ! read_into "review-after-$number" "$pull"; then
  wait "$comparison" || :
  exit 1
fi
wait "$comparison" || :
exec "$gate" review-route "$repo" "$number" "$head" "$main" \
  "$dir/review-before-$number.json" "$dir/review-files-$number.json" "$dir/review-after-$number.json" "$dir/review-compare-$number.json"
