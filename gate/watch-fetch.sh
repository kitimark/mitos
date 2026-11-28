#!/usr/bin/env bash
# Usage: gate/watch-fetch.sh <owner/name> <login> <since> <dir>
#
# Saves one real answer of each route the watcher reads into the empty folder <dir>, through
# `gh api` only: REST, read only. The answer of `main` is `<dir>/main.raw`, the raw `--include`
# answer with its header bytes; every other answer is `<dir>/<route>.json`. <since> is a UTC
# time, `YYYY-MM-DDTHH:MM:SSZ`, for the three `Since` routes. `checks`, `runsAt` and `pull` read
# the first open pull request of <login>. `reviews` reads the first of <login>'s open pull
# requests that has a review, among the first ten.
#
# The script prints one line per route on standard output, then one line for each fact the
# readers rely on: every closed pull request on the issues route carries
# `pull_request.merged_at`, no item of either review route carries an app key, and the header
# lines of `main.raw` end before one empty line. A fact with no item to show it prints
# `<route>: unconfirmed: 0 items`. A read that fails leaves no file and prints one line on
# standard error. Exit 1: a read failed, a reader refused its answer, <login> has no open pull
# request, or a fact is unconfirmed or does not hold. Exit 2: usage.
set -u

die() { printf 'watch-fetch: %s\n' "$1" >&2; exit 2; }
[ $# = 4 ] || die "usage: gate/watch-fetch.sh <owner/name> <login> <since> <dir>"
repo=$1 owner=$2 since=$3 out=$4
for tool in gh jq timeout awk; do
  command -v "$tool" >/dev/null 2>&1 || die "$tool is not installed"
done
root=$(cd "$(dirname "$0")/.." && pwd)
(cd "$root" && lake build mitos-gate >/dev/null) || die "lake build mitos-gate failed"
bin="$root/.lake/build/bin/mitos-gate"
export MITOS_WATCH_TEST=1
"$bin" watch argv closedIssuesSince --repo "$repo" --owner "$owner" --since "$since" >/dev/null 2>&1 \
  || die "<owner/name>, <login> or <since> does not read"
mkdir -p -- "$out" || die "cannot make the folder"
[ -z "$(ls -A -- "$out")" ] || die "the folder is not empty"

failed=0
fail() { printf 'watch-fetch: %s\n' "$1" >&2; failed=1; }

file_of() {
  if [ "$1" = main ]; then printf '%s/main.raw' "$out"; else printf '%s/%s.json' "$out" "$1"; fi
}

save() {
  local route=$1 file text argv
  shift
  file=$(file_of "$route")
  rm -f -- "$file"
  if ! text=$("$bin" watch argv "$route" --repo "$repo" --owner "$owner" "$@" 2>/dev/null); then
    fail "$route has no argv"
    return 1
  fi
  mapfile -t argv <<<"$text"
  if ! timeout -k 5 120 gh "${argv[@]}" >"$file.part" 2>/dev/null </dev/null; then
    rm -f -- "$file.part"
    fail "the read of $route failed"
    return 1
  fi
  mv -- "$file.part" "$file"
}

report() {
  local route=$1 file lines
  file=$(file_of "$route")
  [ -f "$file" ] || return 1
  if ! lines=$("$bin" watch read "$route" --owner "$owner" "$file" 2>"$out/$route.err"); then
    fail "$route: $(head -n 1 "$out/$route.err")"
    return 1
  fi
  rm -f -- "$out/$route.err"
  printf '%s: %s read, %s refused\n' "$route" \
    "$(printf '%s' "$lines" | grep -c -v '^refused ')" "$(printf '%s' "$lines" | grep -c '^refused ')"
}

fetch() { save "$@" && report "$1"; }

fetch main
fetch runs
fetch openPulls
fetch closedIssuesSince --since "$since"
fetch issueCommentsSince --since "$since"
fetch reviewCommentsSince --since "$since"

heads=''
[ -f "$out/openPulls.json" ] && heads=$(jq -r --arg o "$owner" \
  '[.[][] | select(.user.login == $o)][:10][] | "\(.number) \(.head.sha)"' \
  "$out/openPulls.json" 2>/dev/null)
if [ -z "$heads" ]; then
  fail "$owner has no open pull request, so checks, reviews, runsAt and pull are not read"
else
  read -r pr sha <<<"$heads"
  fetch checks --pr "$pr" --sha "$sha"
  while read -r pr sha; do
    save reviews --pr "$pr" --sha "$sha" || break
    [ "$(jq '[.[][]] | length' "$out/reviews.json" 2>/dev/null)" = 0 ] || break
  done <<<"$heads"
  report reviews
  read -r pr sha <<<"$heads"
  fetch runsAt --pr "$pr" --sha "$sha"
  fetch pull --pr "$pr"
fi

fact() {
  local route=$1 items=$2 others=$3 line=$4
  if [ "$items" = 0 ]; then
    printf '%s: unconfirmed: 0 items\n' "$route"
    failed=1
  else
    printf '%s: %s\n' "$route" "$line"
    [ "$others" = 0 ] || fail "$route: not as the readers assume"
  fi
}

if [ -f "$out/closedIssuesSince.json" ] && read -r pulls bare < <(jq -r '
    [.[][] | select(has("pull_request"))]
    | "\(length) \(map(select(.pull_request | has("merged_at") | not)) | length)"' \
    "$out/closedIssuesSince.json" 2>/dev/null); then
  fact closedIssuesSince "$pulls" "$bare" \
    "$pulls pull requests, $((pulls - bare)) with pull_request.merged_at"
fi
for route in reviewCommentsSince reviews; do
  if [ -f "$out/$route.json" ] && read -r items keyed < <(jq -r \
    '"\([.[][]] | length) \([.[][] | select(has("performed_via_github_app"))] | length)"' \
    "$out/$route.json" 2>/dev/null); then
    fact "$route" "$items" "$keyed" "$items items, $keyed with an app key"
  fi
done
if [ -f "$out/main.raw" ]; then
  awk '
    NR == 1 { status = ($0 ~ /\r$/ ? "CR LF" : "LF"); next }
    $0 == "\r" { blank = 1; exit }
    { if ($0 ~ /\r$/) cr++; else lf++ }
    END {
      printf "main: the status line ends in %s, %d header lines end in CR LF and %d do not, %s\n",
        status, cr, lf, (blank ? "then one empty CR LF line" : "and no empty CR LF line follows")
      exit !blank
    }' "$out/main.raw" || fail "main: not as the readers assume"
fi

exit "$failed"
