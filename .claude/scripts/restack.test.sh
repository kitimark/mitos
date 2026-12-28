#!/usr/bin/env bash
# Cases for restack.sh, each on a fresh scratch remote with the stack main <- low <- high.
set -euo pipefail
script=$(cd "$(dirname "$0")" && pwd)/restack.sh
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_SYSTEM=/dev/null GIT_EDITOR=true
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t.test GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t.test
failed=0 n=0

commit() { printf '%s\n' "$3" >"$2"; git add "$2"; git commit -qm "$1"; }
ok() { if "${@:2}" >"$work/out" 2>&1; then echo "ok   $1"; else failed=1; echo "FAIL $1"; sed 's/^/    /' "$work/out"; fi; }
no() {
  if "${@:3}" >"$work/out" 2>&1; then failed=1; echo "FAIL $1: it passed"
  elif ! grep -qF -- "$2" "$work/out"; then failed=1; echo "FAIL $1: no [$2]"; sed 's/^/    /' "$work/out"
  else echo "ok   $1"; fi
}
same() { if [ "$2" = "$3" ]; then echo "ok   $1"; else failed=1; echo "FAIL $1: [$2], wanted [$3]"; fi; }
subjects() { git log --reverse --format=%s "$1" | tr '\n' ' '; }

# A clone in which main has moved since the stack left it.
fresh() {
  n=$((n + 1))
  git init -q --bare -b main "$work/$n.git"
  git clone -q "$work/$n.git" "$work/$n" 2>/dev/null
  cd "$work/$n"
  git checkout -q -b main 2>/dev/null || true
  commit base a 1; git push -q origin main
  git checkout -q -b low; commit low1 l 1; commit low2 l 2
  git checkout -q -b high; commit high1 h 1
  git push -q origin low high
  git checkout -q main; commit "${1:-moved}" "${2:-m}" "${3:-1}"; git push -q origin main
  git checkout -q high
}
other() { git clone -q "$work/$n.git" "$work/$n.other"; }

fresh
ok "start rebases the stack" "$script" start low high
same "nothing is pushed yet" "$(subjects origin/high)" "base low1 low2 high1 "
ok "push" "$script" push
git fetch -q
same "each branch replays its own commits" "$(subjects origin/low)/$(subjects origin/high)" \
  "base moved low1 low2 /base moved low1 low2 high1 "
no "the notes are gone after a push" "no restack is in progress" "$script" push

fresh clash l other
no "a conflict stops" "low stopped; resolve the conflict" "$script" start low high
no "continue waits for the rebase" "a rebase is in progress" "$script" continue
no "so does push" "a rebase is in progress" "$script" push
printf 'both\n' >l; git add l; git rebase --continue >/dev/null 2>&1 || true
printf '2\n' >l; git add l; git rebase --continue >/dev/null 2>&1 || true
no "push refuses a half-rebased stack" "high is not on top of the branch below it" "$script" push
ok "continue rebases the rest" "$script" continue
same "the resolved parent's commits appear once" "$(subjects high)" "base clash low1 low2 high1 "
ok "push after a conflict" "$script" push

fresh
"$script" start low high >/dev/null 2>&1
other
git -C "$work/$n.other" checkout -q high
(cd "$work/$n.other" && commit theirs t 1 && git push -q origin high)
git fetch -q
no "a push by someone else is refused, even once fetched" "the push failed and moved no branch" "$script" push
git fetch -q
same "neither branch moved" "$(subjects origin/low)/$(subjects origin/high)" \
  "base low1 low2 /base low1 low2 high1 theirs "
ok "forget" "$script" forget
git checkout -q main; git branch -q -f low origin/low
no "a local branch that lacks remote commits" "local high lacks commits of origin/high" "$script" start low high

# The base of `high` landed as one squash commit, so its own first commit's parent is the old base.
fresh
old=$(git rev-parse low)
git checkout -q main; commit squashed l 2; git push -q origin main; git checkout -q high
ok "a branch whose base merged" "$script" start --old-base "$old" high
same "it replays only its own commit" "$(subjects high)" "base moved squashed high1 "
no "a second start" "a restack is in progress" "$script" start high
"$script" forget
no "an old base outside the branch" "is not in the history of low" "$script" start --old-base origin/main low

fresh
git branch -q -D low
ok "a branch with no local copy" "$script" start low high
"$script" forget

fresh
echo dirty >h
no "a dirty worktree" "the worktree has changes" "$script" start low high
git checkout -q h; "$script" forget
no "main" "main is no stack branch" "$script" start main
no "a branch named twice" "a branch is named twice" "$script" start low low
no "an unknown branch" "the fetch failed" "$script" start gone
no "no branch" "restack.sh start" "$script" start
exit "$failed"
