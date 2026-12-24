#!/usr/bin/env bash
# Rebases a stack of branches onto origin/main and pushes it, so that each branch replays only its
# own commits and the push drops nobody else's.
#
#   restack.sh start [--old-base <commit>] <bottom> [<next>...]
#       Fetch, note every branch's remote tip and old base, then rebase bottom-up. The bottom
#       branch's old base is origin/main. --old-base names another one, for a branch whose base
#       merged: the parent of the branch's own first commit.
#   restack.sh continue
#       After a conflict: resolve it, run git rebase --continue, then this. It rebases what is left.
#   restack.sh push
#       Push every branch in one atomic push, each leased to the tip that start noted.
#   restack.sh forget
#       Drop the notes of a restack that will not be pushed. It moves no branch.
#
# The notes are in the Git directory, so a later fetch cannot move a lease. Exit 0: done. Exit 1:
# refused, or stopped on a conflict, with the next step on stderr. Exit 2: usage.
set -euo pipefail

die() { printf 'restack: %s\n' "$*" >&2; exit 1; }
usage() { sed -n '5,14p' "$0" | sed 's/^# \{0,1\}//' >&2; exit 2; }

notes=$(git rev-parse --path-format=absolute --git-common-dir)/mitos-restack
branches=() tips=() bases=() main=''

load() {
  [ -f "$notes" ] || die "no restack is in progress; run restack.sh start first"
  local branch tip base
  { read -r main
    while read -r branch tip base; do branches+=("$branch") tips+=("$tip") bases+=("$base"); done
  } <"$notes"
}

below() { if [ "$1" -eq 0 ]; then echo "$main"; else git rev-parse "refs/heads/${branches[$1 - 1]}"; fi; }

no_rebase() {
  [ ! -d "$(git rev-parse --git-path rebase-merge)" ] && [ ! -d "$(git rev-parse --git-path rebase-apply)" ] \
    || die "a rebase is in progress; finish it with git rebase --continue, or drop it with git rebase --abort"
}

# A branch that already holds the branch below it needs nothing, so a second run resumes.
replay() {
  local i onto
  no_rebase
  [ -z "$(git status --porcelain --untracked-files=no)" ] || die "the worktree has changes; commit or stash them"
  for i in "${!branches[@]}"; do
    onto=$(below "$i")
    git merge-base --is-ancestor "$onto" "refs/heads/${branches[i]}" && continue
    git rebase -q --onto "$onto" "${bases[i]}" "${branches[i]}" \
      || die "${branches[i]} stopped; resolve the conflict, run git rebase --continue, then restack.sh continue"
  done
  echo "restack: ${branches[*]} rebased; run the checks, then restack.sh push"
}

start() {
  local old='' i branch tip
  if [ "${1:-}" = --old-base ]; then [ $# -ge 2 ] || usage; old=$2; shift 2; fi
  [ $# -ge 1 ] || usage
  [ ! -e "$notes" ] || die "a restack is in progress; finish it with continue and push, or drop it with forget"
  no_rebase
  [ -z "$(printf '%s\n' "$@" | sort | uniq -d)" ] || die "a branch is named twice"
  for branch in "$@"; do
    if [ "$branch" = main ] || ! git check-ref-format --branch "$branch" >/dev/null 2>&1; then
      die "$branch is no stack branch"
    fi
  done
  git fetch -q origin main "$@" || die "the fetch failed"
  main=$(git rev-parse refs/remotes/origin/main)
  if [ -n "$old" ]; then
    old=$(git rev-parse -q --verify "$old^{commit}") || die "--old-base names no commit"
    git merge-base --is-ancestor "$old" "refs/remotes/origin/$1" || die "--old-base is not in the history of $1"
  fi
  for branch in "$@"; do
    tip=$(git rev-parse "refs/remotes/origin/$branch")
    git show-ref -q --verify "refs/heads/$branch" || git branch -q --no-track "$branch" "$tip"
    git merge-base --is-ancestor "$tip" "refs/heads/$branch" \
      || die "local $branch lacks commits of origin/$branch, and the push would drop them; merge or reset it first"
    branches+=("$branch") tips+=("$tip")
  done
  for i in "${!branches[@]}"; do bases+=("$(below "$i")"); done
  [ -z "$old" ] || bases[0]=$old
  { echo "$main"
    for i in "${!branches[@]}"; do echo "${branches[i]} ${tips[i]} ${bases[i]}"; done
  } >"$notes"
  replay
}

push() {
  local i leases=() refs=()
  load
  no_rebase
  for i in "${!branches[@]}"; do
    git merge-base --is-ancestor "$(below "$i")" "refs/heads/${branches[i]}" \
      || die "${branches[i]} is not on top of the branch below it; run restack.sh continue"
    leases+=("--force-with-lease=refs/heads/${branches[i]}:${tips[i]}")
    refs+=("refs/heads/${branches[i]}:refs/heads/${branches[i]}")
  done
  git push --atomic "${leases[@]}" origin "${refs[@]}" \
    || die "the push failed and moved no branch; if a lease was stale, someone else pushed: forget, take their commits, then start again"
  rm -f "$notes"
}

command=${1:-}
[ $# -eq 0 ] || shift
case $command in
  start) start "$@" ;;
  continue) [ $# -eq 0 ] || usage; load; replay ;;
  push) [ $# -eq 0 ] || usage; push ;;
  forget) [ $# -eq 0 ] || usage; load; rm -f "$notes" ;;
  *) usage ;;
esac
