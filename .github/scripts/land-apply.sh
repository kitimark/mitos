#!/usr/bin/env bash
# shellcheck disable=SC2016
# Usage: .github/scripts/land-apply.sh <owner/name> <dir> <replay-dir>
# land.yml's apply: makes the one write that decide's plan names (LAND_PLAN, the plan of
# `mitos-gate land`), each pinned (#744, row C; amendment #178, section 4):
#   push   reads the pull request again, takes the replay from <replay-dir>/replay.bundle only
#          when the bundle's one head is the planned replay and it is built on onto, reads main
#          again, and pushes with --force-with-lease=refs/heads/<branch>:<expect> and the app token.
#   merge  reads the pull request and its conversation again, reads main again, then makes the
#          one rebase-merge pinned to the head with the app token.
#   rerun  reads the pull request and the gate's run again, and re-runs the run's failed jobs only
#          while the run is still the cancelled attempt that the snapshot read, with GH_TOKEN.
# A push or a merge with no onto is refused, because its pins hold only on the main it was planned
# on. Env: LAND_MERGE (the switch: no write unless on), GITHUB_RUN_ATTEMPT, GITHUB_REPOSITORY_OWNER,
# GITHUB_REPOSITORY_OWNER_ID, GH_TOKEN, LAND_APP_TOKEN, LAND_PLAN, and for a merge LAND_PR,
# LAND_HEAD, LAND_APPROVAL, LAND_DIGEST and LAND_REQUIRES_SPEC.
# Writes <dir>/outcome.json, one line, and `outcome=<that line>` to $GITHUB_OUTPUT:
#   {"kind":"stopped","why":"off|attempt|input|onto|read|pr|label|digest|approval|main|bundle|run"}
#   {"kind":"merged","main":"<40 hex>"}   {"kind":"pushed","head":"<40 hex>"}
#   {"kind":"rerun","run":"<run id>"}     {"kind":"refused","status":"405|409|lease"}
#   {"kind":"failed","status":"<3 digits>|none|push"}
# Exit 0: an outcome was written. Exit 1: none could be, or a push or a re-run failed (its outcome
# is written first), so the run shows red. Exit 2: usage.
set -u
die() { printf 'land-apply: %s\n' "$1" >&2; exit 2; }
[ $# = 3 ] || die "usage: land-apply.sh <owner/name> <dir> <replay-dir>"
repo=$1 out=$2 replays=$3
[[ $repo =~ ^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ && $repo != */. && $repo != */.. ]] \
  || die "<owner/name> is not a repository name"
for tool in gh jq git timeout sha256sum sed grep; do
  command -v "$tool" >/dev/null 2>&1 || die "$tool is not installed"
done
digester=${LAND_DIGEST_SCRIPT:-$(dirname "$0")/land-digest.sh}
mkdir -p -- "$out" || die "cannot make the folder"
[ -z "$(ls -A -- "$out")" ] || die "the folder is not empty"

written() {
  local line
  line=$(jq -cn "$@") || exit 1
  printf '%s\n' "$line" >"$out/outcome.json" || exit 1
  [ -z "${GITHUB_OUTPUT:-}" ] || printf 'outcome=%s\n' "$line" >>"$GITHUB_OUTPUT" || exit 1
  printf 'land-apply: %s\n' "$line"
}
outcome() { written "$@"; exit 0; }
failed() { written --arg s "$1" '{kind: "failed", status: $s}'; exit 1; }
stop() { outcome --arg why "$1" '{kind: "stopped", why: $why}'; }
read_to() { timeout -k 5 120 gh api "$2" >"$out/$1.json" 2>"$out/$1.err" </dev/null; }
pages_to() { timeout -k 5 120 gh api --paginate --slurp "$2" >"$out/$1.json" 2>"$out/$1.err" </dev/null; }
status_of() { sed -n 's/.*(HTTP \([0-9][0-9][0-9]\))$/\1/p' "$1" | tail -n 1; }

[ "${LAND_MERGE:-}" = on ] || stop off
[ "${GITHUB_RUN_ATTEMPT:-}" = 1 ] || stop attempt
owner=${GITHUB_REPOSITORY_OWNER:-} owner_id=${GITHUB_REPOSITORY_OWNER_ID:-} plan=${LAND_PLAN:-}
[[ $owner =~ ^[A-Za-z0-9-]{1,39}$ && $owner_id =~ ^[1-9][0-9]{0,19}$ && $repo == "$owner"/* &&
  -n ${GH_TOKEN:-} && -n ${LAND_APP_TOKEN:-} ]] || stop input
shape() {
  jq -e "def sha: type == \"string\" and test(\"^[0-9a-f]{40}$\");
    def id: type == \"number\" and . >= 1 and floor == .; type == \"object\" and ($1)" \
    <<<"$plan" >/dev/null 2>&1
}
field() { jq -r --arg k "$1" '.[$k] | tostring' <<<"$plan"; }
kind=
if shape '.kind == "push" and (keys - ["onto"]) == ["expect", "kind", "pr", "replay"]
    and (.pr | id) and (.expect | sha) and (.replay | sha) and ((has("onto") | not) or (.onto | sha))'; then
  kind=push
elif shape '.kind == "merge" and (keys - ["onto"]) == ["head", "kind", "pr"] and (.pr | id)
    and (.head | sha) and ((has("onto") | not) or (.onto | sha))'; then
  kind=merge
elif shape '.kind == "rerun" and keys == ["attempt", "head", "kind", "pr", "run"] and (.pr | id)
    and (.head | sha) and (.run | id) and (.attempt | id)'; then
  kind=rerun
fi
[ -n "$kind" ] || stop input
pr=$(field pr) onto=$(jq -r '.onto // ""' <<<"$plan")
[[ $pr =~ ^[1-9][0-9]{0,6}$ ]] || stop input
[ "$kind" = rerun ] || [ -n "$onto" ] || stop onto

pull_is() {
  read_to pr "repos/$repo/pulls/$pr" || stop read
  jq -e --arg h "$1" --arg r "$repo" --argjson n "$pr" '.number == $n and .state == "open"
    and .draft == false and .merged == false and .head.sha == $h and .base.ref == "main"
    and .base.repo.full_name == $r and .head.repo.full_name == $r' "$out/pr.json" >/dev/null 2>&1 \
    || stop pr
}
main_is_onto() {
  local live
  read_to main "repos/$repo/branches/main" || stop read
  live=$(jq -r '.commit.sha | strings' "$out/main.json" 2>/dev/null)
  [[ $live =~ ^[0-9a-f]{40}$ ]] || stop read
  [ "$live" = "$onto" ] || stop main
}
helper='!f() { test "$1" = get || exit 0; printf "username=x-access-token\npassword=%s\n" "$LAND_GIT_TOKEN"; }; f'
git_as() {
  local token=$1
  shift
  LAND_GIT_TOKEN=$token GIT_TERMINAL_PROMPT=0 timeout -k 5 120 git -c credential.helper= \
    -c "credential.helper=$helper" "$@" </dev/null
}

push() {
  local expect replay branch g bundle url
  expect=$(field expect) replay=$(field replay)
  pull_is "$expect"
  branch=$(jq -r '.head.ref | strings' "$out/pr.json")
  { [ -n "$branch" ] && [ "$branch" != main ] && git check-ref-format "refs/heads/$branch"; } || stop pr
  bundle=$replays/replay.bundle g=$out/replay.git url=https://github.com/$repo.git
  { [ -f "$bundle" ] && git init -q --bare "$g" >/dev/null 2>&1; } || stop bundle
  git_as "$GH_TOKEN" -C "$g" fetch -q --no-tags --depth=1 "$url" "$onto" >"$out/onto.out" 2>"$out/onto.err" \
    || stop read
  git -C "$g" fetch -q --no-tags "$bundle" refs/land/replay:refs/land/replay >/dev/null 2>&1 \
    || stop bundle
  [ "$(git -C "$g" rev-parse -q --verify 'refs/land/replay^{commit}')" = "$replay" ] || stop bundle
  git -C "$g" merge-base --is-ancestor "$onto" "$replay" >/dev/null 2>&1 || stop bundle
  main_is_onto
  if git_as "$LAND_APP_TOKEN" -C "$g" push --porcelain --no-verify \
    "--force-with-lease=refs/heads/$branch:$expect" "$url" "$replay:refs/heads/$branch" \
    >"$out/push.out" 2>"$out/push.err"; then
    outcome --arg h "$replay" '{kind: "pushed", head: $h}'
  fi
  if grep -qF '[rejected] (stale info)' "$out/push.out" "$out/push.err"; then
    outcome '{kind: "refused", status: "lease"}'
  fi
  failed push
}

rerun() {
  local head run attempt status
  head=$(field head) run=$(field run) attempt=$(field attempt)
  [[ $run =~ ^[1-9][0-9]{0,19}$ && $attempt =~ ^[1-9][0-9]{0,4}$ ]] || stop input
  pull_is "$head"
  read_to run "repos/$repo/actions/runs/$run" || stop read
  jq -e --argjson id "$run" --argjson a "$attempt" --arg h "$head" '.id == $id and .run_attempt == $a
    and .status == "completed" and .conclusion == "cancelled" and .head_sha == $h' "$out/run.json" \
    >/dev/null 2>&1 || stop run
  if timeout -k 5 120 gh api -X POST "repos/$repo/actions/runs/$run/rerun-failed-jobs" \
    >"$out/rerun.json" 2>"$out/rerun.err" </dev/null; then
    outcome --arg r "$run" '{kind: "rerun", run: $r}'
  fi
  status=$(status_of "$out/rerun.err")
  failed "${status:-none}"
}

merge() {
  local head approval digest requires_spec now main status code
  head=${LAND_HEAD:-} approval=${LAND_APPROVAL:-} digest=${LAND_DIGEST:-}
  requires_spec=${LAND_REQUIRES_SPEC:-}
  [[ ${LAND_PR:-} = "$pr" && $head = "$(field head)" && $head =~ ^[0-9a-f]{40}$ &&
    $approval =~ ^[1-9][0-9]{0,19}$ && $digest =~ ^[0-9a-f]{64}$ &&
    ($requires_spec = true || $requires_spec = false) ]] || stop input
  pull_is "$head"
  if [ "$requires_spec" = true ]; then
    jq -e '.labels | type == "array" and any(.[]; .name == "spec-approved")' "$out/pr.json" \
      >/dev/null 2>&1 || stop label
  fi
  pages_to comments "repos/$repo/issues/$pr/comments?per_page=100" || stop read
  pages_to review-comments "repos/$repo/pulls/$pr/comments?per_page=100" || stop read
  pages_to reviews "repos/$repo/pulls/$pr/reviews?per_page=100" || stop read
  now=$("$digester" "$out/comments.json" "$out/review-comments.json" "$out/reviews.json") || stop read
  [ "$now" = "$digest" ] || stop digest
  jq -e --argjson id "$approval" --arg o "$owner" --argjson oid "$owner_id" \
    '[.[][] | select(.id == $id)] | length == 1 and (.[0] | .user.login == $o and .user.id == $oid
      and .user.type == "User" and .performed_via_github_app == null and .created_at == .updated_at)' \
    "$out/comments.json" >/dev/null 2>&1 || stop approval
  main_is_onto
  GH_TOKEN=$LAND_APP_TOKEN timeout -k 5 120 gh api -X PUT "repos/$repo/pulls/$pr/merge" \
    -f merge_method=rebase -f "sha=$head" >"$out/merge.json" 2>"$out/merge.err" </dev/null
  code=$?
  if [ "$code" = 0 ]; then
    main=$(jq -er 'select(.merged == true) | .sha' "$out/merge.json" 2>/dev/null) \
      && [[ $main =~ ^[0-9a-f]{40}$ ]] && outcome --arg m "$main" '{kind: "merged", main: $m}'
    outcome '{kind: "failed", status: "200"}'
  fi
  status=$(status_of "$out/merge.err")
  case $status in
    405 | 409) outcome --arg s "$status" '{kind: "refused", status: $s}' ;;
    [0-9][0-9][0-9]) outcome --arg s "$status" '{kind: "failed", status: $s}' ;;
  esac
  if read_to after "repos/$repo/pulls/$pr" &&
    main=$(jq -er --arg h "$head" 'select(.merged == true and .head.sha == $h) | .merge_commit_sha' \
      "$out/after.json" 2>/dev/null) && [[ $main =~ ^[0-9a-f]{40}$ ]]; then
    outcome --arg m "$main" '{kind: "merged", main: $m}'
  fi
  outcome '{kind: "failed", status: "none"}'
}

case $kind in
  push) push ;;
  merge) merge ;;
  rerun) rerun ;;
esac
stop input
