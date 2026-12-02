#!/usr/bin/env bash
# shellcheck disable=SC2016
set -u

root=$(cd "$(dirname "$0")/../.." && pwd)
script=${LAND_APPLY_SH:-$root/.github/scripts/land-apply.sh}
digester=$root/.github/scripts/land-digest.sh
command -v jq >/dev/null 2>&1 || { echo "FAIL jq is not installed"; exit 1; }
real=${LAND_APPLY_GATE:-}
if [ -z "$real" ]; then
  (cd "$root" && lake build mitos-gate >/dev/null) || { echo "FAIL lake build mitos-gate"; exit 1; }
  real=$root/.lake/build/bin/mitos-gate
fi
real_git=$(command -v git) || { echo "FAIL git is not installed"; exit 1; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
: >"$tmp/gitconfig"
export GIT_CONFIG_GLOBAL=$tmp/gitconfig GIT_CONFIG_NOSYSTEM=1

run_mutants() {
  local n=0 survived=0 jobs i
  jobs=$(nproc 2>/dev/null) && [[ $jobs =~ ^[1-9][0-9]*$ ]] || jobs=2
  mutant() {
    local copy
    n=$((n + 1))
    copy=$tmp/mutant-$n
    mkdir -p "$copy"
    printf '%s\n' "$1" >"$copy/name"
    cp "$script" "$copy/land-apply.sh"
    cp "$digester" "$copy/land-digest.sh"
    sed -i -e "$2" "$copy/land-apply.sh"
    if cmp -s "$copy/land-apply.sh" "$script"; then
      echo unchanged >"$copy/result"
      return
    fi
    while [ "$(jobs -rp | wc -l)" -ge "$jobs" ]; do wait -n; done
    (
      if LAND_APPLY_SH=$copy/land-apply.sh LAND_APPLY_GATE=$real "$0" --cases >"$copy/log" 2>&1; then
        echo survived >"$copy/result"
      else
        echo killed >"$copy/result"
      fi
    ) &
  }
  in_push='/^push() {$/,/^}$/'
  in_merge='/^merge() {$/,/^}$/'
  in_rerun='/^rerun() {$/,/^}$/'
  lease='"--force-with-lease=refs\/heads\/\$branch:\$expect"'
  mutant "the lease is removed" "s/$lease //"
  mutant "the push is a plain --force" "s/$lease/--force/"
  mutant "the lease names no commit" "s/$lease/--force-with-lease/"
  mutant "the lease is pinned to the live head" \
    "s/$lease/\"--force-with-lease=refs\/heads\/\$branch:\$(git ls-remote \"\$url\" \"refs\/heads\/\$branch\" | cut -f1)\"/"
  mutant "the push does not check main" "${in_push}s/^  main_is_onto\$/  :/"
  mutant "the merge does not check main" "${in_merge}s/^  main_is_onto\$/  :/"
  mutant "a push with no onto goes on" \
    's/^if shape .\.kind == "push" and keys == \["expect", "kind", "onto", "pr", "replay"\]$/if shape '"'"'.kind == "push" and (keys - ["onto"]) == ["expect", "kind", "pr", "replay"]/; s/ and (\.replay | sha) and (\.onto | sha)/ and (.replay | sha) and ((has("onto") | not) or (.onto | sha))/'
  mutant "a merge with no onto goes on" \
    's/^elif shape .\.kind == "merge" and keys == \["head", "kind", "onto", "pr"\] and (\.pr | id)$/elif shape '"'"'.kind == "merge" and (keys - ["onto"]) == ["head", "kind", "pr"] and (.pr | id)/; s/^    and (\.head | sha) and (\.onto | sha)/    and (.head | sha) and ((has("onto") | not) or (.onto | sha))/'
  mutant "the bundle's head is not compared with the replay" \
    's/^  \[ "\$(git -C "\$g" rev-parse -q --verify .refs\/land\/replay^{commit}.)" = "\$replay" \] || stop bundle$/  :/'
  mutant "the replay need not be built on onto" \
    's/^  git -C "\$g" merge-base --is-ancestor "\$onto" "\$replay" >\/dev\/null 2>&1 || stop bundle$/  :/'
  mutant "the push does not read the pull request again" "${in_push}s/^  pull_is \"\$expect\"\$/  :/"
  mutant "the push may name main" 's/ \&\& \[ "\$branch" != main \]//'
  mutant "the push takes the read token" 's/git_as "\$LAND_APP_TOKEN" -C/git_as "$GH_TOKEN" -C/'
  mutant "a second attempt writes" 's/^\[ "\${GITHUB_RUN_ATTEMPT:-}" = 1 \] || stop attempt$/:/'
  mutant "an unknown plan is idle" 's/^\[ -n "\$kind" \] || stop input$/[ -n "$kind" ] || exit 0/'
  mutant "the re-run ignores the attempt the snapshot read" 's/\.id == \$id and \.run_attempt == \$a$/.id == $id/'
  mutant "the re-run ignores the state of the run" \
    's/^    and \.status == "completed" and \.conclusion == "cancelled" and \.head_sha == \$h. "\$out\/run.json" \\$/    and .head_sha == $h'"'"' "$out\/run.json" \\/'
  mutant "the re-run does not read the pull request again" "${in_rerun}s/^  pull_is \"\$head\"\$/  :/"
  mutant "a failed push is green" 's/^  failed push$/  outcome '"'"'{kind: "failed", status: "push"}'"'"'/'
  mutant "the merge is not pinned" 's/ -f "sha=\$head"//'
  mutant "the switch does not stop a write" 's/^\[ "\${LAND_MERGE:-}" = on \] || stop off$/:/'
  wait
  for i in $(seq "$n"); do
    case $(cat "$tmp/mutant-$i/result" 2>/dev/null) in
      killed) echo "ok   mutant $i killed: $(cat "$tmp/mutant-$i/name")" ;;
      unchanged) echo "FAIL mutant $i did not apply: $(cat "$tmp/mutant-$i/name")"; survived=1 ;;
      *) echo "FAIL mutant $i survived: $(cat "$tmp/mutant-$i/name")"; survived=1 ;;
    esac
  done
  echo "$n mutants"
  return "$survived"
}

if [ "${1:-}" != --cases ]; then
  "$0" --cases || exit 1
  run_mutants
  exit
fi

pass=0 fail=0
ok() { echo "ok   $1"; pass=$((pass + 1)); }
bad() {
  echo "FAIL $1"
  shift
  for line in "$@"; do echo "  | $line"; done
  fail=$((fail + 1))
}
problems=()
start() { problems=(); }
note() { problems+=("$@"); }
finish() { if [ ${#problems[@]} = 0 ]; then ok "$1"; else bad "$1" "${problems[@]}"; fi; }

head=1111111111111111111111111111111111111111
main=2222222222222222222222222222222222222222
onto=4444444444444444444444444444444444444444
merge_plan=$(jq -cn --arg h "$head" --arg o "$onto" '{kind: "merge", pr: 153, head: $h, onto: $o}')
rerun_plan=$(jq -cn --arg h "$head" '{kind: "rerun", pr: 153, head: $h, run: 901, attempt: 1}')
mkdir -p "$tmp/bin" "$tmp/seed"
jq -n --arg h "$head" '{number:153,state:"open",draft:false,merged:false,
  head:{sha:$h,ref:"feature",repo:{full_name:"owner/mitos"}},base:{ref:"main",repo:{full_name:"owner/mitos"}},
  labels:[{name:"spec-approved"}]}' >"$tmp/seed/pr.json"
jq -n --arg h "$head" '[[{id:450,user:{login:"owner",id:7,type:"User"},
  performed_via_github_app:null,created_at:"2026-11-15T08:00:00Z",updated_at:"2026-11-15T08:00:00Z",
  body:("/land "+$h)},{id:451,user:{login:"github-actions[bot]",id:8,type:"Bot"},
  performed_via_github_app:{slug:"github-actions"},created_at:"2026-11-15T07:00:00Z",
  updated_at:"2026-11-15T07:00:00Z",body:"prior report"}]]' >"$tmp/seed/comments.json"
echo '[[{"id":460,"pull_request_review_id":470,"user":{"login":"reviewer"},"performed_via_github_app":null,"created_at":"2026-11-15T07:00:00Z","updated_at":"2026-11-15T07:00:00Z","body":"review comment"}]]' >"$tmp/seed/review-comments.json"
echo '[[{"id":470,"user":{"login":"reviewer"},"performed_via_github_app":null,"state":"COMMENTED","commit_id":"1111111111111111111111111111111111111111","submitted_at":"2026-11-15T07:00:00Z","body":"review"}]]' >"$tmp/seed/reviews.json"
jq -n --arg h "$head" '{id:901,run_attempt:1,status:"completed",conclusion:"cancelled",head_sha:$h}' \
  >"$tmp/seed/run.json"
base_digest=$("$digester" "$tmp/seed/comments.json" "$tmp/seed/review-comments.json" "$tmp/seed/reviews.json") \
  || { echo "FAIL seed digest"; exit 1; }

tg() { "$real_git" -C "$1" -c user.name=test -c user.email=test@example.invalid -c commit.gpgsign=false "${@:2}"; }
git_fixture() {
  local w=$tmp/git/work t r2tree
  mkdir -p "$w" "$tmp/bundles"
  tg "$tmp/git" init -q --bare template.git
  tg "$tmp/git/template.git" config uploadpack.allowAnySHA1InWant true
  tg "$w" init -q -b main
  echo base >"$w/base" && tg "$w" add base && tg "$w" commit -qm base
  m0=$(tg "$w" rev-parse HEAD)
  echo m1 >"$w/m" && tg "$w" add m && tg "$w" commit -qm main
  m1=$(tg "$w" rev-parse HEAD)
  tg "$w" checkout -q -b feature "$m0"
  echo p >"$w/p" && tg "$w" add p && tg "$w" commit -qm feature
  p=$(tg "$w" rev-parse HEAD)
  echo q >"$w/q" && tg "$w" add q && tg "$w" commit -qm other
  q=$(tg "$w" rev-parse HEAD)
  tg "$w" push -q "$tmp/git/template.git" "$m1:refs/heads/main" "$p:refs/heads/feature" "$q:refs/heads/other"
  t=$(tg "$w" merge-tree --write-tree "--merge-base=$m0" "$m1" "$p")
  r=$(GIT_AUTHOR_DATE="1700000001 +0000" GIT_COMMITTER_DATE="1700000002 +0000" tg "$w" commit-tree "$t" -p "$m1" -m feature)
  r2=$(GIT_AUTHOR_DATE="1700000003 +0000" GIT_COMMITTER_DATE="1700000004 +0000" tg "$w" commit-tree "$t" -p "$m1" -m "feature, again")
  x=$(GIT_AUTHOR_DATE="1700000005 +0000" GIT_COMMITTER_DATE="1700000006 +0000" tg "$w" commit-tree "$t" -p "$r" -m child)
  r2tree=$(tg "$w" rev-parse "$p^{tree}")
  off=$(GIT_AUTHOR_DATE="1700000007 +0000" GIT_COMMITTER_DATE="1700000008 +0000" tg "$w" commit-tree "$r2tree" -p "$m0" -m "not on onto")
  bundle_of good "$r" "^$m1"
  bundle_of again "$r2" "^$m1"
  bundle_of child "$x" "^$m1"
  bundle_of off "$off"
  bundle_of unknown "$r" "^$q"
  head -c 300 "$tmp/bundles/good.bundle" >"$tmp/bundles/cut.bundle"
}
bundle_of() {
  local name=$1 tip=$2
  shift 2
  tg "$tmp/git/work" update-ref refs/land/replay "$tip"
  tg "$tmp/git/work" bundle create -q "$tmp/bundles/$name.bundle" refs/land/replay "$@"
}
git_fixture
push_plan=$(jq -cn --arg e "$p" --arg r "$r" --arg o "$m1" '{kind: "push", pr: 153, expect: $e, replay: $r, onto: $o}')
jq --arg h "$p" '.head.sha = $h' "$tmp/seed/pr.json" >"$tmp/seed/push-pr.json"

cat >"$tmp/bin/gh" <<'STUB'
#!/usr/bin/env bash
printf '%s|%s\n' "${GH_TOKEN:-}" "$*" >>"$STUB_DIR/calls"
jq -cn --arg token "${GH_TOKEN:-}" --args '{token:$token,args:$ARGS.positional}' -- "$@" >>"$STUB_DIR/requests"
[ "$1" = api ] || exit 64
case "$*" in
  'api repos/owner/mitos/pulls/153')
    route=pr
    if [ -e "$STUB_DIR/put" ]; then
      [ ! -e "$STUB_DIR/read-back" ] || exit 64
      touch "$STUB_DIR/read-back"
      route=after
    fi ;;
  'api repos/owner/mitos/branches/main') route=main ;;
  'api repos/owner/mitos/actions/runs/901') route=run ;;
  'api --paginate --slurp repos/owner/mitos/issues/153/comments?per_page=100') route=comments ;;
  'api --paginate --slurp repos/owner/mitos/pulls/153/comments?per_page=100') route=review-comments ;;
  'api --paginate --slurp repos/owner/mitos/pulls/153/reviews?per_page=100') route=reviews ;;
  "api -X PUT repos/owner/mitos/pulls/153/merge -f merge_method=rebase -f sha=$STUB_HEAD")
    [ ! -e "$STUB_DIR/put" ] || exit 64
    touch "$STUB_DIR/put"
    for route in pr comments review-comments reviews main; do
      [ -e "$STUB_DIR/read-$route" ] || { echo "merge before $route" >&2; exit 64; }
    done
    case ${STUB_MERGE:-merged} in
      merged) jq -cn --arg m "$STUB_MAIN" '{merged:true,sha:$m}' ;;
      unmerged) echo '{"merged":false,"message":"not merged"}' ;;
      malformed) echo '{"merged":true,"sha":"not a commit"}' ;;
      lost) echo 'connection closed' >&2; exit 1 ;;
      *) printf 'gh: refused (HTTP %s)\n' "$STUB_MERGE" >&2; exit 1 ;;
    esac
    exit 0 ;;
  'api -X POST repos/owner/mitos/actions/runs/901/rerun-failed-jobs')
    [ ! -e "$STUB_DIR/post" ] || exit 64
    touch "$STUB_DIR/post"
    for route in pr run; do
      [ -e "$STUB_DIR/read-$route" ] || { echo "re-run before $route" >&2; exit 64; }
    done
    case ${STUB_RERUN:-201} in
      201) exit 0 ;;
      lost) echo 'connection closed' >&2; exit 1 ;;
      *) printf 'gh: refused (HTTP %s)\n' "$STUB_RERUN" >&2; exit 1 ;;
    esac ;;
  *) echo "unexpected call: $*" >&2; exit 64 ;;
esac
if [ "$route" != after ]; then
  [ ! -e "$STUB_DIR/read-$route" ] || exit 64
  touch "$STUB_DIR/read-$route"
fi
[ "${STUB_FAIL:-}" != "$route" ] || { echo "read failed" >&2; exit 1; }
if [ "${STUB_JUNK:-}" = "$route" ]; then echo 'not JSON'; exit 0; fi
if [ "$route" = main ]; then jq -cn --arg m "$STUB_LIVE_MAIN" '{commit:{sha:$m}}'; exit 0; fi
cat "$STUB_DIR/reads/$route.json"
if [ "$route" = reviews ] && [ "${STUB_LATE_HOLD:-}" = 1 ]; then
  jq '.[0] += [.[0][0] | .id=499 | .body="/hold"
    | .created_at="2026-11-15T08:01:00Z" | .updated_at=.created_at]' \
    "$STUB_DIR/reads/comments.json" >"$STUB_DIR/late-hold.json"
  mv "$STUB_DIR/late-hold.json" "$STUB_DIR/reads/comments.json"
fi
STUB
cat >"$tmp/bin/git" <<'STUB'
#!/usr/bin/env bash
printf '%s|%s\n' "${LAND_GIT_TOKEN:-}" "$*" >>"$STUB_DIR/git-calls"
exec "$REAL_GIT" "$@"
STUB
chmod +x "$tmp/bin/gh" "$tmp/bin/git"

prepare() {
  dir=$tmp/runs/$1
  rm -rf "$dir"
  mkdir -p "$dir/reads" "$dir/replay" "$dir/remote/owner"
  cp "$tmp/seed/"*.json "$dir/reads/"
  jq --arg m "$main" '.merged=true | .merge_commit_sha=$m' "$dir/reads/pr.json" >"$dir/reads/after.json"
  cp -R "$tmp/git/template.git" "$dir/remote/owner/mitos.git"
  printf '[url "file://%s/"]\n\tinsteadOf = https://github.com/\n' "$dir/remote" >"$dir/gitconfig"
  : >"$dir/calls"
  : >"$dir/requests"
  : >"$dir/git-calls"
}
prepare_push() {
  prepare "$1"
  cp "$tmp/seed/push-pr.json" "$dir/reads/pr.json"
  cp "$tmp/bundles/${2:-good}.bundle" "$dir/replay/replay.bundle"
}
change() {
  local file=$1 filter=$2
  jq "$filter" "$dir/reads/$file.json" >"$dir/changed.json" \
    && mv "$dir/changed.json" "$dir/reads/$file.json"
}
digest_now() { "$digester" "$dir/reads/comments.json" "$dir/reads/review-comments.json" "$dir/reads/reviews.json"; }
run() {
  code=0
  env -u LAND_DIGEST_SCRIPT PATH="$tmp/bin:$PATH" STUB_DIR="$dir" STUB_HEAD="$head" STUB_MAIN="$main" \
    STUB_LIVE_MAIN="$onto" STUB_FAIL= STUB_JUNK= STUB_LATE_HOLD= STUB_MERGE=merged STUB_RERUN=201 \
    REAL_GIT="$real_git" GIT_CONFIG_GLOBAL="$dir/gitconfig" GIT_CONFIG_NOSYSTEM=1 LAND_MERGE=on \
    GITHUB_RUN_ATTEMPT=1 GITHUB_REPOSITORY_OWNER=owner GITHUB_REPOSITORY_OWNER_ID=7 GH_TOKEN=read-token \
    LAND_APP_TOKEN=app-token-secret LAND_PLAN="$merge_plan" LAND_PR=153 LAND_HEAD="$head" \
    LAND_APPROVAL=450 LAND_DIGEST="$base_digest" LAND_REQUIRES_SPEC=false GITHUB_OUTPUT="$dir/output" \
    "$@" "$script" owner/mitos "$dir/out" "$dir/replay" >"$dir/stdout" 2>"$dir/stderr" || code=$?
}
push_run() {
  run LAND_PLAN="$push_plan" STUB_LIVE_MAIN="$m1" LAND_PR= LAND_HEAD= LAND_APPROVAL= LAND_DIGEST= \
    LAND_REQUIRES_SPEC= "$@"
}
rerun_run() {
  run LAND_PLAN="$rerun_plan" LAND_PR= LAND_HEAD= LAND_APPROVAL= LAND_DIGEST= LAND_REQUIRES_SPEC= "$@"
}
exits() { [ "$code" = "$1" ] || note "exit $code, expected $1" "$(cat "$dir/stderr")"; }
outcome() {
  exits "${2:-0}"
  local expected=$1 actual
  actual=$(cat "$dir/out/outcome.json" 2>/dev/null)
  [ "$(wc -l <"$dir/out/outcome.json" 2>/dev/null)" = 1 ] || note "outcome is not one line"
  jq -e --argjson want "$expected" '. == $want' <<<"$actual" >/dev/null 2>&1 \
    || note "outcome $actual, expected $expected"
  [ "$(cat "$dir/output" 2>/dev/null)" = "outcome=$actual" ] || note "output does not carry the outcome"
}
stopped() { outcome "{\"kind\":\"stopped\",\"why\":\"$1\"}"; no_write; }
no_write() {
  [ ! -e "$dir/put" ] || note "a stopped run sent PUT"
  [ ! -e "$dir/post" ] || note "a stopped run sent POST"
  ! grep -q '| *push' "$dir/git-calls" || note "a stopped run pushed"
}
no_call() {
  [ ! -s "$dir/calls" ] || note "unexpected calls: $(cat "$dir/calls")"
  [ ! -s "$dir/git-calls" ] || note "unexpected git calls: $(cat "$dir/git-calls")"
}
one_put() {
  [ "$(jq -s '[.[] | select(.args[1] == "-X" and .args[2] == "PUT")] | length' "$dir/requests")" = 1 ] \
    || note "PUT was not sent exactly once"
}
branch_is() {
  local now
  now=$("$real_git" -C "$dir/remote/owner/mitos.git" rev-parse --verify -q refs/heads/feature)
  [ "$now" = "$1" ] || note "the remote branch is at $now, expected $1"
}
pushes() { grep -c '^[^|]*|.* push ' "$dir/git-calls"; }

start
prepare merged
run
outcome "{\"kind\":\"merged\",\"main\":\"$main\"}"
one_put
want_calls=$(printf '%s\n' \
  'read-token|api repos/owner/mitos/pulls/153' \
  'read-token|api --paginate --slurp repos/owner/mitos/issues/153/comments?per_page=100' \
  'read-token|api --paginate --slurp repos/owner/mitos/pulls/153/comments?per_page=100' \
  'read-token|api --paginate --slurp repos/owner/mitos/pulls/153/reviews?per_page=100' \
  'read-token|api repos/owner/mitos/branches/main' \
  "app-token-secret|api -X PUT repos/owner/mitos/pulls/153/merge -f merge_method=rebase -f sha=$head")
[ "$(cat "$dir/calls")" = "$want_calls" ] || note "calls: $(cat "$dir/calls")"
[ ! -s "$dir/git-calls" ] || note "a merge called git: $(cat "$dir/git-calls")"
finish merges-once-pinned-to-the-head-and-onto

start
for value in off ON true 'on ' ''; do
  for plan in "$merge_plan" "$push_plan" "$rerun_plan"; do
    prepare "off-${value// /_}"
    run LAND_MERGE="$value" LAND_PLAN="$plan"
    stopped off
    no_call
  done
done
finish the-switch-off-writes-nothing

start
for value in 2 0 01 ''; do
  for plan in "$merge_plan" "$push_plan" "$rerun_plan"; do
    prepare "attempt-$value"
    run GITHUB_RUN_ATTEMPT="$value" LAND_PLAN="$plan"
    stopped attempt
    no_call
  done
done
finish a-second-attempt-writes-nothing

start
prepare no-plan
run LAND_PR=
stopped input
no_call
finish no-merge-plan-calls-nothing

start
for value in LAND_PR=012 LAND_PR=12345678 LAND_PR=154 LAND_HEAD=AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA \
  LAND_HEAD=abc LAND_HEAD=3333333333333333333333333333333333333333 LAND_APPROVAL=0 LAND_DIGEST=abc \
  GITHUB_REPOSITORY_OWNER_ID=no GH_TOKEN= LAND_APP_TOKEN= LAND_REQUIRES_SPEC= LAND_REQUIRES_SPEC=True \
  LAND_REQUIRES_SPEC=0; do
  prepare "input-${value%%=*}-${value#*=}"
  run "$value"
  stopped input
  no_call
done
finish bad-input-calls-nothing

start
for plan in '' 'null' '[]' '"merge"' 'not JSON' '{"kind":"idle"}' '{"kind":"other","pr":153}' \
  "$(jq -c '.kind = "squash"' <<<"$merge_plan")" "$(jq -c '. + {extra: 1}' <<<"$merge_plan")" \
  "$(jq -c '.pr = 0' <<<"$merge_plan")" "$(jq -c '.pr = "153"' <<<"$merge_plan")" \
  "$(jq -c '.pr = 12345678' <<<"$merge_plan")" "$(jq -c '.onto = "abc"' <<<"$merge_plan")" \
  "$(jq -c 'del(.head)' <<<"$merge_plan")" "$(jq -c '.expect = "abc"' <<<"$push_plan")" \
  "$(jq -c 'del(.replay)' <<<"$push_plan")" "$(jq -c '. + {head: .expect}' <<<"$push_plan")" \
  "$(jq -c '.run = 0' <<<"$rerun_plan")" "$(jq -c '.attempt = "1"' <<<"$rerun_plan")" \
  "$(jq -c 'del(.attempt)' <<<"$rerun_plan")" "$(jq -c '. + {onto: .head}' <<<"$rerun_plan")"; do
  prepare plan
  run LAND_PLAN="$plan"
  stopped input
  no_call
done
finish a-plan-that-is-no-write-stops-before-any-call

start
for plan in "$(jq -c 'del(.onto)' <<<"$merge_plan")" "$(jq -c 'del(.onto)' <<<"$push_plan")"; do
  prepare no-onto
  [ "$(jq -r .kind <<<"$plan")" = merge ] || cp "$tmp/bundles/good.bundle" "$dir/replay/replay.bundle"
  run LAND_PLAN="$plan" STUB_LIVE_MAIN="$m1"
  stopped input
  no_call
done
finish a-push-or-merge-with-no-onto-is-refused

while IFS='|' read -r name filter; do
  start
  prepare "$name"
  change pr "$filter"
  run
  stopped pr
  finish "$name"
done <<'CASES'
a-moved-head-stops|.head.sha="3333333333333333333333333333333333333333"
a-draft-stops|.draft=true
a-closed-or-merged-pull-request-stops|.state="closed"
a-merged-pull-request-stops|.merged=true
another-base-stops|.base.ref="other"
another-base-repository-stops|.base.repo.full_name="owner/other"
a-fork-stops|.head.repo.full_name="outsider/mitos"
CASES

while IFS='|' read -r name file filter; do
  start
  prepare "$name"
  change "$file" "$filter"
  run
  stopped digest
  finish "$name"
done <<'CASES'
a-new-comment-stops|comments|.[0] += [.[0][0] | .id=499 | .body="/hold"]
an-edited-comment-stops|comments|.[0][0].body="edited"
a-deleted-comment-stops|comments|.[0] |= map(select(.id != 451))
an-edited-review-stops|reviews|.[0][0].body="edited review"
a-new-review-comment-stops|review-comments|.[0] += [.[0][0] | .id=461]
a-bot-edit-stops|comments|.[0][1].body="new report"
CASES

while IFS='|' read -r name filter; do
  start
  prepare "$name"
  change comments "$filter"
  run LAND_DIGEST="$(digest_now)"
  stopped approval
  finish "$name"
done <<'CASES'
an-approval-from-another-login-stops|.[0][0].user.login="outsider"
the-same-login-with-another-id-stops|.[0][0].user.id=99
an-approval-with-an-app-stops|.[0][0].performed_via_github_app={slug:"claude"}
an-edited-approval-stops|.[0][0].updated_at="2026-11-15T08:01:00Z"
an-absent-approval-stops|.[0] |= map(select(.id != 450))
a-bot-approval-stops|.[0][0].user.type="Bot"
a-duplicate-approval-stops|.[0] += [.[0][0]]
CASES

start
for route in pr comments review-comments reviews main; do
  prepare "failed-$route"
  run STUB_FAIL="$route"
  stopped read
  prepare "junk-$route"
  run STUB_JUNK="$route"
  if [ "$route" = pr ]; then stopped pr; else stopped read; fi
done
finish a-failed-read-stops

start
prepare merge-main-moved
run STUB_LIVE_MAIN="$main"
stopped main
grep -qF 'api repos/owner/mitos/branches/main' "$dir/calls" || note "main was not read again"
finish a-merge-stops-when-main-moved

start
for labels in '[]' 'null' '["spec-approved"]' '[{"name":"Spec-Approved"}]'; do
  prepare "missing-spec-${#labels}"
  change pr ".labels=$labels"
  run LAND_REQUIRES_SPEC=true
  stopped label
done
prepare spec-approved
run LAND_REQUIRES_SPEC=true
outcome "{\"kind\":\"merged\",\"main\":\"$main\"}"
one_put
prepare spec-not-required
change pr '.labels=[]'
run LAND_REQUIRES_SPEC=false
outcome "{\"kind\":\"merged\",\"main\":\"$main\"}"
one_put
finish the-required-spec-label-is-read-again

start
for label_plan in "$merge_plan" "$rerun_plan" "$push_plan"; do
  prepare "route-label-removed-$(jq -r .kind <<<"$label_plan")"
  original_head=$(jq -r '.head // .expect' <<<"$label_plan")
  change pr ".labels=[] | .head.sha=\"$original_head\""
  run LAND_PLAN="$(jq -c '. + {requiresLabel:true}' <<<"$label_plan")"
  stopped label
done
finish removal-of-the-label-that-selected-protected-policy-stops-the-write

start
for status in 405 409; do
  prepare "refused-$status"
  run STUB_MERGE="$status"
  outcome "{\"kind\":\"refused\",\"status\":\"$status\"}"
  one_put
  [ ! -e "$dir/read-back" ] || note "$status retried a read"
done
finish 405-and-409-are-refusals-with-no-retry

start
for status in 401 403 422 500; do
  prepare "failed-$status"
  run STUB_MERGE="$status"
  outcome "{\"kind\":\"failed\",\"status\":\"$status\"}"
  one_put
  [ ! -e "$dir/read-back" ] || note "$status retried a read"
done
finish another-status-is-a-failure

start
for answer in unmerged malformed; do
  prepare "bad-200-$answer"
  run STUB_MERGE="$answer"
  outcome '{"kind":"failed","status":"200"}'
  one_put
done
finish a-200-that-did-not-merge-is-a-failure

start
for answer in merged open moved malformed unread; do
  prepare "lost-$answer"
  case $answer in
    open) change after '.merged=false' ;;
    moved) change after '.head.sha="3333333333333333333333333333333333333333"' ;;
    malformed) change after '.merge_commit_sha="junk"' ;;
  esac
  run STUB_MERGE=lost STUB_FAIL="$([ "$answer" = unread ] && echo after)"
  if [ "$answer" = merged ]; then
    outcome "{\"kind\":\"merged\",\"main\":\"$main\"}"
  else
    outcome '{"kind":"failed","status":"none"}'
  fi
  one_put
  [ "$(wc -l <"$dir/calls")" = 7 ] || note "$answer did not read back once"
  [ -e "$dir/read-back" ] || note "$answer did not read back"
done
finish a-lost-answer-reads-once

start
prepare late-hold
run STUB_LATE_HOLD=1
outcome "{\"kind\":\"merged\",\"main\":\"$main\"}"
one_put
jq -e 'any(.[][]; .body == "/hold")' "$dir/reads/comments.json" >/dev/null \
  || note "the later hold was not injected"
jq -e 'all(.[][]; .body != "/hold")' "$dir/out/comments.json" >/dev/null \
  || note "a hold after the cutoff was read"
[ "$(wc -l <"$dir/calls")" = 6 ] || note "the last conversation read was not the cutoff"
finish a-hold-after-the-last-conversation-read-is-outside-the-cutoff

start
prepare_push pushed
push_run
outcome "{\"kind\":\"pushed\",\"head\":\"$r\"}"
branch_is "$r"
want_calls=$(printf '%s\n' 'read-token|api repos/owner/mitos/pulls/153' 'read-token|api repos/owner/mitos/branches/main')
[ "$(cat "$dir/calls")" = "$want_calls" ] || note "calls: $(cat "$dir/calls")"
[ "$(pushes)" = 1 ] || note "the push was not made exactly once"
grep -qF -- "push --porcelain --no-verify --force-with-lease=refs/heads/feature:$p https://github.com/owner/mitos.git $r:refs/heads/feature" \
  "$dir/git-calls" || note "the push is not the pinned one: $(grep ' push ' "$dir/git-calls")"
grep -qF -- "fetch -q --no-tags --depth=1 https://github.com/owner/mitos.git $m1" "$dir/git-calls" \
  || note "onto was not fetched: $(cat "$dir/git-calls")"
[ "$(sed -n '/ push /=' "$dir/git-calls")" = "$(wc -l <"$dir/git-calls")" ] || note "the push is not the last git call"
finish push-uses-pinned-lease

start
prepare_push push-main-moved
push_run STUB_LIVE_MAIN="$q"
stopped main
branch_is "$p"
prepare_push push-main-unread
push_run STUB_FAIL=main
stopped read
branch_is "$p"
finish push-stops-when-main-moved

start
prepare_push lease-first
remote=$dir/remote
push_run
outcome "{\"kind\":\"pushed\",\"head\":\"$r\"}"
prepare_push lease-same
rm -rf "$dir/remote" && cp -R "$remote" "$dir/remote"
push_run
outcome "{\"kind\":\"pushed\",\"head\":\"$r\"}"
branch_is "$r"
prepare_push lease-second again
rm -rf "$dir/remote" && cp -R "$remote" "$dir/remote"
push_run LAND_PLAN="$(jq -c --arg r "$r2" '.replay = $r' <<<"$push_plan")"
outcome '{"kind":"refused","status":"lease"}'
branch_is "$r"
finish second-push-from-one-read-is-refused

start
prepare_push moved-branch
"$real_git" -C "$dir/remote/owner/mitos.git" update-ref refs/heads/feature "$q"
push_run
outcome '{"kind":"refused","status":"lease"}'
branch_is "$q"
finish a-branch-moved-after-the-read-is-refused-by-the-lease

start
for bundle in child unknown cut; do
  prepare_push "bundle-$bundle" "$bundle"
  push_run
  stopped bundle
  branch_is "$p"
done
prepare_push bundle-missing
rm "$dir/replay/replay.bundle"
push_run
stopped bundle
branch_is "$p"
prepare_push bundle-off off
push_run LAND_PLAN="$(jq -c --arg r "$off" '.replay = $r' <<<"$push_plan")"
stopped bundle
branch_is "$p"
finish a-bundle-that-is-not-the-replay-on-onto-stops

while IFS='|' read -r name filter; do
  start
  prepare_push "push-$name"
  change pr "$filter"
  push_run
  stopped pr
  branch_is "$p"
  finish "push-$name"
done <<'CASES'
reads-the-pull-request-again|.head.sha="3333333333333333333333333333333333333333"
of-a-closed-pull-request-stops|.state="closed"
of-a-draft-stops|.draft=true
of-a-fork-stops|.head.repo.full_name="outsider/mitos"
to-another-base-stops|.base.ref="other"
to-main-stops|.head.ref="main"
to-a-bad-branch-name-stops|.head.ref="bad..name"
to-no-branch-stops|del(.head.ref)
CASES

start
prepare_push onto-unfetched
push_run LAND_PLAN="$(jq -c '.onto = "5555555555555555555555555555555555555555"' <<<"$push_plan")" \
  STUB_LIVE_MAIN=5555555555555555555555555555555555555555
stopped read
branch_is "$p"
prepare_push push-pr-unread
push_run STUB_FAIL=pr
stopped read
finish a-failed-read-before-a-push-stops

start
prepare_push push-rejected
printf '#!/bin/sh\necho declined >&2\nexit 1\n' >"$dir/remote/owner/mitos.git/hooks/pre-receive"
chmod +x "$dir/remote/owner/mitos.git/hooks/pre-receive"
push_run
outcome '{"kind":"failed","status":"push"}' 1
branch_is "$p"
finish a-failed-push-is-red

start
prepare rerun
rerun_run
outcome '{"kind":"rerun","run":"901"}'
want_calls=$(printf '%s\n' 'read-token|api repos/owner/mitos/pulls/153' \
  'read-token|api repos/owner/mitos/actions/runs/901' \
  'read-token|api -X POST repos/owner/mitos/actions/runs/901/rerun-failed-jobs')
[ "$(cat "$dir/calls")" = "$want_calls" ] || note "calls: $(cat "$dir/calls")"
[ ! -s "$dir/git-calls" ] || note "a re-run called git"
finish reruns-the-cancelled-attempt-the-snapshot-read

while IFS='|' read -r name filter; do
  start
  prepare "rerun-$name"
  change run "$filter"
  rerun_run
  stopped run
  finish "a-rerun-$name"
done <<'CASES'
of-a-later-attempt-stops|.run_attempt=2
of-a-running-run-stops|.status="in_progress" | .conclusion=null
of-a-run-that-did-not-cancel-stops|.conclusion="failure"
of-a-run-at-another-head-stops|.head_sha="3333333333333333333333333333333333333333"
of-another-run-stops|.id=902
CASES

start
prepare rerun-moved
change pr '.head.sha="3333333333333333333333333333333333333333"'
rerun_run
stopped pr
for route in pr run; do
  prepare "rerun-unread-$route"
  rerun_run STUB_FAIL="$route"
  stopped read
done
prepare rerun-junk-run
rerun_run STUB_JUNK=run
stopped run
finish a-rerun-reads-the-pull-request-and-the-run-again

start
for status in 403 409 500 lost; do
  prepare "rerun-failed-$status"
  rerun_run STUB_RERUN="$status"
  if [ "$status" = lost ]; then outcome '{"kind":"failed","status":"none"}' 1
  else outcome "{\"kind\":\"failed\",\"status\":\"$status\"}" 1; fi
done
finish a-failed-rerun-is-red

start
while IFS= read -r request; do
  jq -e '(if .args[1] == "-X" and .args[2] == "PUT"
    then .token == "app-token-secret" else .token == "read-token" end)
    and all(.args[]; contains("app-token-secret") | not)' <<<"$request" >/dev/null \
    || note "token outside the merge request: $request"
done < <(cat "$tmp/runs/"*/requests)
while IFS='|' read -r token args; do
  case $token in
    app-token-secret) [[ $args == *" push "* ]] || note "the app token reached git $args" ;;
    read-token) [[ $args == *" fetch -q --no-tags --depth=1 "* ]] || note "the read token reached git $args" ;;
    '') [[ $args != *" push "* && $args != *"--depth=1"* ]] || note "git went out with no token: $args" ;;
    *) note "git saw the token $token" ;;
  esac
  [[ $args != *token-secret* && $args != *read-token* ]] || note "a token is in git's arguments: $args"
done < <(cat "$tmp/runs/"*/git-calls)
if grep -rlF --exclude-dir=reads --exclude-dir=remote --exclude=calls --exclude=requests \
  --exclude=git-calls 'app-token-secret' "$tmp/runs"; then
  note "the app token reached an output or saved response"
elif [ "$?" != 1 ]; then
  note "the app token search failed"
fi
finish the-app-token-only-pushes-and-merges

start
helper=$(sed -n 's/^[^|]*|-c credential.helper= -c credential.helper=\(.*\) -C .* push .*$/\1/p' \
  "$tmp/runs/pushed/git-calls")
[ -n "$helper" ] || note "no credential helper on the push"
given=$(printf 'protocol=https\nhost=github.com\npath=owner/mitos.git\n\n' | LAND_GIT_TOKEN=tok-1 \
  GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 "$real_git" -c credential.helper= \
  -c "credential.helper=$helper" credential fill 2>&1)
{ grep -qx 'username=x-access-token' <<<"$given" && grep -qx 'password=tok-1' <<<"$given"; } \
  || note "the helper gave: $given"
finish the-credential-helper-hands-git-the-token

start
joined=$(sed -e ':a' -e '/\\$/N; s/\\\n//; ta' "$script")
calls=$(grep -E '(^|[[:space:]])gh api' <<<"$joined")
[ "$(grep -cE 'timeout -k 5 120 gh api' <<<"$calls")" = "$(wc -l <<<"$calls")" ] \
  || note "a call has no timeout"
[ "$(wc -l <<<"$calls")" = 4 ] || note "unexpected gh call sites: $calls"
[ "$(grep -cE '(^|[[:space:]])git_as "' <<<"$joined")" = 2 ] || note "unexpected git network call sites"
grep -qE '^  LAND_GIT_TOKEN=\$token GIT_TERMINAL_PROMPT=0 timeout -k 5 120 git ' <<<"$joined" \
  || note "the git network call has no timeout"
finish every-call-has-a-timeout

start
awk '!/^#/ && /merge-async|bypass_rules|merge_method=(squash|merge)/ {print; bad=1}
  END {exit bad}' "$script" \
  || note "another merge route or method"
[ "$(grep -cF 'gh api -X PUT' "$script")" = 1 ] || note "there is not one PUT site"
no_other_merge_route() {
  local status=0
  grep -rlE --exclude='*.test.sh' --exclude=land-apply.sh \
    'pulls/[^[:space:]]*/merge|gh[[:space:]]+pr[[:space:]]+merge|mergePullRequest|enablePullRequestAutoMerge|auto-merge' \
    "$1" >/dev/null || status=$?
  case $status in
    0) return 1 ;;
    1) return 0 ;;
    *) return 2 ;;
  esac
}
if no_other_merge_route "$root/.github"; then
  :
else
  route_status=$?
  if [ "$route_status" = 1 ]; then note "another merge route"; else note "the merge route search failed"; fi
fi
finish no-merge-async-no-bypass

start
mkdir -p "$tmp/route-fixtures"
for mutation in 'gh pr merge 1 --admin' 'gh api graphql -f query=mergePullRequest' \
  'gh api graphql -f query=enablePullRequestAutoMerge' 'gh pr merge 1 --auto-merge' \
  'gh api -X PUT "repos/$1/pulls/"$2"/merge"'; do
  printf '%s\n' "$mutation" >"$tmp/route-fixtures/other.sh"
  route_status=0
  no_other_merge_route "$tmp/route-fixtures" || route_status=$?
  [ "$route_status" = 1 ] || note "an alternate merge route was accepted"
done
rm "$tmp/route-fixtures/other.sh"
printf '%s\n' 'gh pr merge 1 --admin' >"$tmp/route-fixtures/allowed.test.sh"
printf '%s\n' 'gh api -X PUT "repos/$1/pulls/$2/merge"' >"$tmp/route-fixtures/land-apply.sh"
no_other_merge_route "$tmp/route-fixtures" || note "the intended source exclusions were lost"
mkdir -p "$tmp/route-bin"
printf '%s\n' '#!/usr/bin/env bash' 'exit 2' >"$tmp/route-bin/grep"
chmod +x "$tmp/route-bin/grep"
route_status=0
PATH="$tmp/route-bin:$PATH" no_other_merge_route "$tmp/route-fixtures" || route_status=$?
[ "$route_status" = 2 ] || note "a merge-route scan error was not refused"
finish alternate-merge-routes-and-scan-errors-are-refused

start
"$real" workflow pins "$root" || note "decoded workflow authority pins were refused"
finish holds-the-key-only-to-push-and-merge


mkdir -p "$tmp/live305"
cat >"$tmp/live305/comments.json" <<'JSON'
[[{"id":6895672172,"user":{"login":"coderabbitai[bot]"},"performed_via_github_app":{"slug":"coderabbitai"},"created_at":"2026-11-15T14:09:02Z","updated_at":"2026-11-15T19:03:25Z","body":"<!-- coderabbit-ai-generated:v1 -->\n\n<!-- This is an auto-generated comment: sum"},{"id":6896156566,"user":{"login":"kitimark"},"performed_via_github_app":{"slug":"claude"},"created_at":"2026-11-15T14:33:14Z","updated_at":"2026-11-15T14:33:14Z","body":"CodeRabbit's security concern on a651c31 is fixed in 184a10e. The concern: an ow"}]]
JSON
cat >"$tmp/live305/review-comments.json" <<'JSON'
[[{"id":4579039280,"pull_request_review_id":5911523649,"user":{"login":"coderabbitai[bot]"},"performed_via_github_app":null,"created_at":"2026-11-15T15:38:40Z","updated_at":"2026-11-15T17:00:29Z","body":"<!-- coderabbit-ai-generated:v1 -->\n\n**<picture><img src=\"https://storage.google"},{"id":4579279405,"pull_request_review_id":5911790351,"user":{"login":"kitimark"},"performed_via_github_app":null,"created_at":"2026-11-15T16:48:42Z","updated_at":"2026-11-15T16:48:42Z","body":"Fixed in 4afe70e, by the second option you named."}]]
JSON
cat >"$tmp/live305/reviews.json" <<'JSON'
[[{"id":5911523649,"user":{"login":"coderabbitai[bot]"},"performed_via_github_app":null,"state":"COMMENTED","commit_id":"ab4fcdbe6a475c1eadff3c347bd23984a3a090a5","submitted_at":"2026-11-15T15:38:41Z","body":"<!-- coderabbit-ai-generated:v1 -->\n\n**Actionable comments posted: 1**\n\n---\n\n<!-"},{"id":5911790351,"user":{"login":"kitimark"},"performed_via_github_app":null,"state":"COMMENTED","commit_id":"4afe70e5132b666b4ed207071c0889ed4f3610b1","submitted_at":"2026-11-15T16:48:42Z","body":""}]]
JSON
digest_file() {
  "$digester" "$dir/reads/comments.json" "$dir/reads/review-comments.json" "$dir/reads/reviews.json" \
    >"$dir/digest" 2>"$dir/digest.err"
}
live_case() {
  prepare "$1"
  cp "$tmp/live305/"*.json "$dir/reads/"
}
live_case digest-base
digest_file || { echo "FAIL live305 digest"; exit 1; }
live_digest=$(cat "$dir/digest")

start
for filter in '.' '[.[][] | .] | reverse | map([.])' '.[0] += [.[0][0]]'; do
  live_case "digest-stable-${#filter}"
  for file in comments review-comments reviews; do change "$file" "$filter"; done
  digest_file || note "digest failed for $filter"
  [ "$(cat "$dir/digest")" = "$live_digest" ] || note "digest changed for $filter"
done
[[ $live_digest =~ ^[0-9a-f]{64}$ ]] || note "digest is not 64 lowercase hex"
finish digest-same-reads-pages-order-and-repeated-items

start
for file in comments review-comments reviews; do
  for filter in '.[0] += [.[0][0] | .id += 1]' '.[0] |= .[1:]' \
    '.[0][0].body += "edited"' '.[0][0].user.login="other"' \
    '.[0][0].performed_via_github_app={slug:"other"}'; do
    live_case "digest-changed-$file-${#filter}"
    change "$file" "$filter"
    digest_file || note "$file digest failed for $filter"
    [ "$(cat "$dir/digest")" != "$live_digest" ] || note "$file ignored $filter"
  done
done
for file in comments review-comments; do
  live_case "digest-time-$file"
  change "$file" '.[0][0].updated_at="2026-11-15T20:00:00Z"'
  digest_file || note "$file digest failed after moved updated_at"
  [ "$(cat "$dir/digest")" != "$live_digest" ] || note "$file ignored moved updated_at"
done
live_case digest-state
change reviews '.[0][0].state="APPROVED"'
digest_file || note "digest failed after changed state"
[ "$(cat "$dir/digest")" != "$live_digest" ] || note "digest ignored changed state"
finish digest-add-delete-edit-time-login-app-and-state

start
for file in comments review-comments reviews; do
  for malformed in flat error empty multiple junk; do
    live_case "digest-bad-$file-$malformed"
    case $malformed in
      flat) change "$file" '.[0]' ;;
      error) echo '{"message":"failed"}' >"$dir/reads/$file.json" ;;
      empty) echo '[]' >"$dir/reads/$file.json" ;;
      multiple) cp "$dir/reads/$file.json" "$dir/extra.json"
        cat "$dir/extra.json" >>"$dir/reads/$file.json" ;;
      junk) echo 'not JSON' >"$dir/reads/$file.json" ;;
    esac
    digest_code=0
    digest_file || digest_code=$?
    [ "$digest_code" = 1 ] || note "$file exited $digest_code for $malformed, expected 1"
    [ ! -s "$dir/digest" ] || note "$file emitted a digest for $malformed"
  done
done
finish digest-malformed-reads-fail-without-a-hash

start
live_case digest-data
payload=$(printf '$(touch %s)\n\140touch %s\140\nlast line' "$dir/command-substitution" "$dir/backticks")
jq --arg body "$payload" '.[0][0].body=$body' "$dir/reads/comments.json" >"$dir/data.json"
mv "$dir/data.json" "$dir/reads/comments.json"
digest_file || note "shell text was not accepted as data"
[ "$(cat "$dir/digest")" != "$live_digest" ] || note "shell text body was ignored"
[ ! -e "$dir/command-substitution" ] && [ ! -e "$dir/backticks" ] || note "body text was executed"
first=$(cat "$dir/digest")
digest_file || note "same shell text failed a second time"
[ "$(cat "$dir/digest")" = "$first" ] || note "the same body changed digest"
finish digest-shell-text-and-newlines-are-data


echo "$pass passed, $fail failed"
[ "$fail" = 0 ]
