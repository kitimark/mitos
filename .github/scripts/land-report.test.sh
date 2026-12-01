#!/usr/bin/env bash
set -u

root=$(cd "$(dirname "$0")/../.." && pwd)
script=$root/.github/scripts/land-report.sh
command -v jq >/dev/null 2>&1 || { echo "FAIL jq is not installed"; exit 1; }
(cd "$root" && lake build mitos-gate >/dev/null) || { echo "FAIL lake build mitos-gate"; exit 1; }
real=$root/.lake/build/bin/mitos-gate
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
pass=0 fail=0
ok() { echo "ok   $1"; pass=$((pass + 1)); }
bad() {
  echo "FAIL $1"
  shift
  for l in "$@"; do echo "  | $l"; done
  fail=$((fail + 1))
}
problems=()
start() { problems=(); }
note() { problems+=("$@"); }
finish() { if [ ${#problems[@]} = 0 ]; then ok "$1"; else bad "$1" "${problems[@]}"; fi; }

head=1111111111111111111111111111111111111111
main=2222222222222222222222222222222222222222
marker='<!-- land-report -->'
run_link=https://github.com/owner/mitos/actions/runs/43
mkdir -p "$tmp/bin"
cat >"$tmp/bin/gh" <<'STUB'
#!/usr/bin/env bash
jq -cn --arg token "${GH_TOKEN:-}" --args '{token:$token,args:$ARGS.positional}' -- "$@" >>"$STUB_DIR/calls"
if [ $# = 4 ] && [ "$1 $2 $3" = 'api --paginate --slurp' ] \
  && [[ $4 =~ ^repos/owner/mitos/issues/([1-9][0-9]*)/comments\?per_page=100$ ]]; then
  pr=${BASH_REMATCH[1]}
  [ "${STUB_FAIL_READ:-}" != "$pr" ] || exit 1
  if [ "${STUB_JUNK_READ:-}" = "$pr" ]; then echo '{"message":"failed"}'; else cat "$STUB_DIR/comments-$pr.json"; fi
elif [ $# = 6 ] && [ "$1 $2 $3" = 'api -X POST' ] && [ "$5" = -f ] \
  && [[ $4 =~ ^repos/owner/mitos/issues/([1-9][0-9]*)/comments$ ]] && [[ $6 = body=* ]]; then
  pr=${BASH_REMATCH[1]} body=${6#body=}
  [ ! -e "$STUB_RUN/posted-$pr" ] || { echo 'duplicate POST' >&2; exit 64; }
  touch "$STUB_RUN/posted-$pr"
  [ "${STUB_FAIL_POST:-}" != "$pr" ] || exit 1
  jq -cn --argjson pr "$pr" --arg body "$body" '{pr:$pr,body:$body}' >>"$STUB_DIR/posts"
  jq --arg body "$body" '(([.[][] | .id] | max // 0) + 1) as $id
    | .[0] += [{id:$id,user:{login:"github-actions[bot]",type:"Bot"},
        performed_via_github_app:{slug:"github-actions"},body:$body}]' \
    "$STUB_DIR/comments-$pr.json" >"$STUB_DIR/changed.json"
  mv "$STUB_DIR/changed.json" "$STUB_DIR/comments-$pr.json"
elif [ $# = 2 ] && [ "$1" = api ] && [[ $2 =~ ^repos/owner/mitos/issues/([1-9][0-9]*)$ ]]; then
  n=${BASH_REMATCH[1]}
  [ "${STUB_FAIL_ISSUE:-}" != "$n" ] || { echo '{"message":"Server Error","status":"500"}'; exit 1; }
  [ -f "$STUB_DIR/issue-$n.json" ] || { echo '{"message":"Not Found","status":"404"}'; exit 1; }
  cat "$STUB_DIR/issue-$n.json"
elif [ $# = 8 ] && [ "$1 $2 $3" = 'api -X PATCH' ] && [[ $4 =~ ^repos/owner/mitos/issues/([1-9][0-9]*)$ ]] \
  && [ "$5 $6 $7 $8" = '-f state=closed -f state_reason=completed' ]; then
  n=${BASH_REMATCH[1]}
  echo "$n" >>"$STUB_DIR/patches"
  [ "${STUB_FAIL_PATCH:-}" != "$n" ] || exit 1
  if [ "${STUB_OPEN_PATCH:-}" = "$n" ]; then cat "$STUB_DIR/issue-$n.json"; exit 0; fi
  jq '.state = "closed" | .state_reason = "completed"' "$STUB_DIR/issue-$n.json" >"$STUB_DIR/changed.json"
  mv "$STUB_DIR/changed.json" "$STUB_DIR/issue-$n.json"
  cat "$STUB_DIR/issue-$n.json"
else
  echo "unexpected call: $*" >&2
  exit 64
fi
STUB
chmod +x "$tmp/bin/gh"

prepare() {
  dir=$tmp/runs/$1
  rm -rf "$dir"
  mkdir -p "$dir"
  for pr in 153 154 155; do echo '[[]]' >"$dir/comments-$pr.json"; done
  : >"$dir/calls"
  : >"$dir/posts"
  : >"$dir/patches"
  invocation=0
}
run() {
  code=0
  invocation=$((invocation + 1))
  mkdir -p "$dir/run-$invocation"
  env PATH="$tmp/bin:$PATH" GH_TOKEN=report-token STUB_DIR="$dir" STUB_RUN="$dir/run-$invocation" \
    STUB_FAIL_READ= STUB_JUNK_READ= STUB_FAIL_POST= STUB_FAIL_ISSUE= STUB_FAIL_PATCH= STUB_OPEN_PATCH= \
    GITHUB_RUN_ID=43 GITHUB_SERVER_URL=https://github.com LAND_PR= LAND_HEAD= LAND_CLOSES= \
    LAND_ANSWERS='[]' LAND_APPLIED=null LAND_APPLY_RESULT=success "$@" "$script" owner/mitos \
    >"$dir/stdout" 2>"$dir/stderr" || code=$?
}
issue() {
  jq -n --argjson n "$1" --arg state "$2" --arg url "https://api.github.com/repos/${3:-owner/mitos}" \
    '{number: $n, repository_url: $url, state: $state, state_reason: null}' >"$dir/issue-$1.json"
}
patched() {
  [ "$(paste -sd ' ' "$dir/patches")" = "$1" ] || note "patched [$(paste -sd ' ' "$dir/patches")], expected [$1]"
}
no_issue_call() {
  ! grep -qE '"repos/owner/mitos/issues/[0-9]+"' "$dir/calls" || note "an issue was read or written: $(cat "$dir/calls")"
}
exits() { [ "$code" = "$1" ] || note "exit $code, expected $1" "$(cat "$dir/stderr")"; }
no_call() { [ ! -s "$dir/calls" ] || note "unexpected calls: $(cat "$dir/calls")"; }
no_post() { [ ! -s "$dir/posts" ] || note "unexpected posts: $(cat "$dir/posts")"; }
body_is() {
  jq -es --argjson pr "$1" --arg body "$2" '[.[] | select(.pr == $pr)] == [{pr:$pr,body:$body}]' \
    "$dir/posts" >/dev/null 2>&1 || note "expected body for #$1: $2" "posts: $(cat "$dir/posts")"
}
answer() {
  jq -cn --argjson pr "$1" --arg line "$2" --arg body "$3" --argjson land "${4:-null}" \
    '[{pr:$pr,line:$line,body:$body,land:$land}]'
}
prior() {
  jq -n --arg body "$2" --argjson id "$1" '[[{id:$id,user:{login:"github-actions[bot]",type:"Bot"},
    performed_via_github_app:{slug:"github-actions"},body:$body}]]' >"$dir/comments-153.json"
}
line="Queued at $head: waiting for gate."
body="$marker"$'\n'"$line"
answers=$(answer 153 "$line" "$body")

start
prepare bodies
fence=$(printf '\140\140\140')
bare_line='This PR touches a path you keep. To approve and merge it, comment only this line:'
bare_body="$marker"$'\n'"$bare_line"$'\n\n'"$fence"$'\n'"/land $head"$'\n'"$fence"
many=$(jq -cn --arg l "$line" --arg b "$body" --arg bl "$bare_line" --arg bb "$bare_body" \
  '[{pr:154,line:$l,body:$b,land:null},{pr:153,line:$bl,body:$bb,land:null}]')
run LAND_ANSWERS="$many"
exits 0
body_is 153 "$bare_body"
body_is 154 "$body"
finish each-answer-posts-its-body

start
prepare same
prior 90 "$body"
run LAND_ANSWERS="$answers"
exits 0
no_post
[ "$(wc -l <"$dir/calls")" = 1 ] || note "dedupe did not make just one read"
finish the-same-answer-posts-nothing

owner_land() {
  jq --argjson id "$1" '.[0] += [{id:$id,user:{login:"owner",type:"User"},
    performed_via_github_app:null,body:"/land"}]' "$dir/comments-153.json" >"$dir/changed.json"
  mv "$dir/changed.json" "$dir/comments-153.json"
}
start
prepare new-land
prior 90 "$body"
owner_land 100
run LAND_ANSWERS="$(answer 153 "$line" "$body" 100)"
exits 0
body_is 153 "$body"
run LAND_ANSWERS="$(answer 153 "$line" "$body" 100)"
exits 0
[ "$(wc -l <"$dir/posts")" = 1 ] || note "the answered /land was answered again"
owner_land 102
run LAND_ANSWERS="$(answer 153 "$line" "$body" 102)"
exits 0
[ "$(wc -l <"$dir/posts")" = 2 ] || note "the next /land was not answered"
finish the-same-answer-to-each-new-land-posts-once

start
prepare old-land
prior 90 "$body"
owner_land 80
run LAND_ANSWERS="$(answer 153 "$line" "$body" 80)"
exits 0
no_post
finish the-same-answer-to-an-answered-land-posts-nothing

start
prepare first-land
owner_land 100
run LAND_ANSWERS="$(answer 153 "$line" "$body" 100)"
exits 0
body_is 153 "$body"
finish a-land-with-no-report-yet-is-answered

start
prepare forged-newer
prior 90 "$body"
owner_land 100
jq '.[0] += [.[0][0] | .id=200 | .user.login="outsider" | .user.type="User"]' \
  "$dir/comments-153.json" >"$dir/changed.json"
mv "$dir/changed.json" "$dir/comments-153.json"
run LAND_ANSWERS="$(answer 153 "$line" "$body" 100)"
exits 0
body_is 153 "$body"
finish a-forged-report-after-the-land-is-not-its-answer

start
named_answer() {
  prepare "named-$1"
  jq -c "$2" "$root/gate/land-fixtures/queue.json" >"$dir/snapshot.json"
  run LAND_ANSWERS="$("$real" land-answers "$dir/snapshot.json" | jq -c .answers)"
  exits 0
  body_is 153 "$marker"$'\n'"$3"
}
own_hold='.prs[0].words += [{"kind":"ownerHold","said":1901}]'
named_answer read "$own_hold | .notes = [{pr: 153, unread: [\"provenance-issue\"], unmet: [], ownerMayDecide: true, ownerWord: \"stands\"}]" \
  'Held at aaa: a read failed (unread provenance-issue). The next run reads again, so no new comment is needed.'
named_answer both "$own_hold | .prs[0].words[0].approves = false | .notes = [{pr: 153, unread: [\"provenance-issue\"], unmet: [], ownerMayDecide: true, ownerWord: \"unnamed\"}]" \
  'Held at aaa: a read failed (unread provenance-issue), and this PR touches a path you keep, which your /land does not approve. Comment /land aaa to go on.'
named_answer hold "$own_hold | .notes = [{pr: 153, unread: [], unmet: [], ownerMayDecide: true}]" \
  'Held by your /hold or an edited comment. Comment /land aaa to go on.'
while IFS='|' read -r part text <&3; do
  named_answer "$part" \
    ".prs[0].rest = false | .notes = [{pr: 153, unread: [], unmet: [\"$part\"], ownerMayDecide: true}]" \
    "Stopped: $text."
done 3<<'PARTS'
footer|a PR body without exactly one footer or with a session link
unanswered|an unanswered owner comment
label|a spec path without the spec-approved label
provenance|unread provenance (provenance admission incomplete)
entry|no provenance entry for the author (provenance admission incomplete)
author|a recorded author that does not cover this head (provenance admission incomplete)
verdict|verdicts short of the reviewer requirements (provenance admission incomplete)
PARTS
named_answer fallback '.prs[0].rest = false' \
  'Stopped: an unanswered owner comment, a missing required label or footer, or unmet author or reviewer verification requirements.'
finish the-tools-named-reasons-are-posted

start
prepare hold-then-unread
prior 2000 "$marker"$'\n''Held by your /hold or an edited comment. Comment /land aaa to go on.'
for unread in '[]' '["provenance-issue"]' '[]'; do
  jq -c ".prs[0].words += [{kind: \"ownerHold\", said: 950}, {kind: \"ownerHold\", said: 1901}]
    | .notes = [{pr: 153, unread: $unread, unmet: [], ownerMayDecide: true, ownerWord: \"held\"}]" \
    "$root/gate/land-fixtures/queue.json" >"$dir/snapshot.json"
  run LAND_ANSWERS="$("$real" land-answers "$dir/snapshot.json" | jq -c .answers)"
  exits 0
done
no_post
[ "$(grep -c 'comments?per_page=100' "$dir/calls")" = 3 ] || note "expected three reads: $(cat "$dir/calls")"
finish a-failed-read-on-the-owners-hold-posts-nothing-new

start
prepare pushed-bare
old_head=3333333333333333333333333333333333333333
prior 90 "${bare_body//$head/$old_head}"
run LAND_ANSWERS="$(answer 153 "$bare_line" "$bare_body")"
exits 0
body_is 153 "$bare_body"
finish a-bare-land-after-a-push-posts-the-new-head

start
prepare newer-different
prior 90 "$body"
jq --arg body "$marker"$'\n''Old answer.' '.[0] = [.[0][0] | .id=100 | .body=$body] + .[0]' \
  "$dir/comments-153.json" >"$dir/changed.json"
mv "$dir/changed.json" "$dir/comments-153.json"
run LAND_ANSWERS="$answers"
exits 0
body_is 153 "$body"
prepare newer-same
prior 100 "$body"
jq --arg body "$marker"$'\n''Old answer.' '.[0] += [.[0][0] | .id=90 | .body=$body]' \
  "$dir/comments-153.json" >"$dir/changed.json"
mv "$dir/changed.json" "$dir/comments-153.json"
run LAND_ANSWERS="$answers"
exits 0
no_post
finish the-newest-report-decides

start
prepare once
run LAND_ANSWERS="$many" LAND_PR=155 LAND_HEAD="$head" LAND_CLOSES='[]' LAND_APPLIED="{\"kind\":\"merged\",\"main\":\"$main\"}"
exits 0
jq -es 'length == 3 and (group_by(.pr) | all(.[]; length == 1))' "$dir/posts" >/dev/null \
  || note "more than one post per pull request"
run LAND_ANSWERS="$many" LAND_PR=155 LAND_HEAD="$head" LAND_CLOSES='[]' LAND_APPLIED="{\"kind\":\"merged\",\"main\":\"$main\"}"
exits 0
[ "$(wc -l <"$dir/posts")" = 3 ] || note "the repeated run posted another unchanged answer"
finish one-post-per-pull-request-per-run

start
for filter in '.user.login="outsider"' '.user.type="User"' \
  '.performed_via_github_app=null' '.performed_via_github_app.slug="other"'; do
  prepare "forged-${#filter}"
  prior 90 "$body"
  jq --argjson comment "$(jq -c ".[0][0] | $filter" "$dir/comments-153.json")" '[[$comment]]' \
    "$dir/comments-153.json" >"$dir/changed.json"
  mv "$dir/changed.json" "$dir/comments-153.json"
  run LAND_ANSWERS="$answers"
  exits 0
  body_is 153 "$body"
done
finish a-forged-marker-is-ignored

start
prepare landed
run LAND_PR=153 LAND_HEAD="$head" LAND_CLOSES='[]' LAND_APPLIED="{\"kind\":\"merged\",\"main\":\"$main\"}"
exits 0
body_is 153 "$marker"$'\n'"Landed $head on your /land. main is $main."
finish landed-names-head-and-main

start
for status in 401 403 422 500 200 none; do
  prepare "failed-$status"
  run LAND_PR=153 LAND_HEAD="$head" LAND_CLOSES='[]' LAND_APPLIED="{\"kind\":\"failed\",\"status\":\"$status\"}"
  exits 1
  body_is 153 "$marker"$'\n'"Merge call failed: $status."$'\n\n'"$run_link"
done
finish a-failed-call-posts-its-status-and-the-run

start
prepare failed-job
run LAND_PR=153 LAND_HEAD="$head" LAND_CLOSES='[]' LAND_APPLY_RESULT=failure
exits 1
body_is 153 "$marker"$'\n''Merge call failed: no outcome.'$'\n\n'"$run_link"
finish a-failed-apply-job-posts-no-outcome

start
for why in digest approval label read off; do
  prepare "stopped-$why"
  case $why in
    digest) expected="Not merged yet at $head: the conversation changed after the decision. Comment /land $head again to go on." ;;
    approval) expected="Not merged yet at $head: the approval is not your unedited comment. Comment /land $head again to go on." ;;
    label) expected="Not merged yet at $head: the spec-approved label changed after the decision. Comment /land $head again to go on." ;;
    read) expected="Not merged yet at $head: a read failed. Comment /land $head again to go on."$'\n\n'"$run_link" ;;
    off) expected='Not merged: the merge switch is off.' ;;
  esac
  run LAND_PR=153 LAND_HEAD="$head" LAND_CLOSES='[]' LAND_APPLIED="{\"kind\":\"stopped\",\"why\":\"$why\"}"
  exits 0
  body_is 153 "$marker"$'\n'"$expected"
done
finish not-merged-yet-for-digest-approval-label-read-off

start
for result in '{"kind":"refused","status":"405"}' '{"kind":"refused","status":"409"}' \
  '{"kind":"stopped","why":"attempt"}' '{"kind":"stopped","why":"input"}' '{"kind":"stopped","why":"pr"}' \
  '{"kind":"stopped","why":"main"}' '{"kind":"stopped","why":"onto"}'; do
  prepare "silent-${#result}"
  run LAND_PR=153 LAND_HEAD="$head" LAND_CLOSES='[]' LAND_APPLIED="$result"
  exits 0
  no_call
done
finish a-refusal-or-another-stop-posts-nothing

start
for result in skipped cancelled; do
  prepare "$result"
  run LAND_PR=153 LAND_HEAD="$head" LAND_CLOSES='[]' LAND_APPLY_RESULT="$result"
  exits 0
  no_call
done
finish a-skipped-or-cancelled-apply-posts-nothing

start
codes=$(sed -nE 's/.*\bstop ([a-z]+).*/\1/p' "$root/.github/scripts/land-apply.sh" | sort -u)
[ "$codes" = 'approval
attempt
bundle
digest
input
label
main
off
onto
pr
read
run' ] || note "an apply stop has no pinned reporting behavior: $codes"
finish why-codes-are-worded

start
for payload in 'null' '{}' 'not JSON' '[{}]' \
  '[{"pr":153,"line":"x","body":"x","land":null}]' \
  '[{"pr":153,"line":"x\ny","body":"<!-- land-report -->\nx\ny","land":null}]' \
  '[{"pr":0,"line":"x","body":"<!-- land-report -->\nx","land":null}]' \
  '[{"pr":1.5,"line":"x","body":"<!-- land-report -->\nx","land":null}]' \
  '[{"pr":"153","line":"x","body":"<!-- land-report -->\nx","land":null}]' \
  '[{"pr":153,"line":"x","body":"<!-- land-report -->\nx","land":null,"extra":1}]' \
  '[{"pr":153,"line":"x","body":"<!-- land-report -->\nx"}]' \
  '[{"pr":153,"line":"x","body":"<!-- land-report -->\nx","land":0}]' \
  '[{"pr":153,"line":"x","body":"<!-- land-report -->\nx","land":1.5}]' \
  '[{"pr":153,"line":"x","body":"<!-- land-report -->\nx","land":"100"}]' \
  '[{"pr":153,"line":"x","body":"<!-- land-report -->\nx","land":false}]' \
  '[{"pr":153,"line":"x","body":"<!-- land-report -->\nx","land":9007199254740992}]'; do
  prepare "bad-answers-${#payload}"
  run LAND_ANSWERS="$payload"
  exits 2
  no_call
done
prepare duplicate-answer
run LAND_ANSWERS="$(jq -c '. + .' <<<"$answers")"
exits 2
no_call
prepare answers-cap
run LAND_ANSWERS="$(jq -cn --arg m "$marker" '[range(1;102) | {pr:.,line:"x",body:($m+"\nx"),land:null}]')"
exits 2
no_call
finish malformed-answers-call-nothing

start
prepare planned-answer
run LAND_PR=153 LAND_HEAD="$head" LAND_CLOSES='[]' LAND_ANSWERS="$answers"
exits 2
no_call
finish the-planned-pr-among-answers-is-refused

start
prepare mentions
run LAND_ANSWERS="$(answer 153 'Hello @owner.' "$marker"$'\n''Hello @owner.')"
exits 2
no_call
while IFS= read -r post; do
  jq -e '.body | contains("@") | not' <<<"$post" >/dev/null || note "a post mentions someone"
done < <(cat "$tmp/runs/"*/posts)
finish no-post-mentions-anyone

start
for failure in failed malformed; do
  prepare "read-$failure"
  if [ "$failure" = failed ]; then more=(STUB_FAIL_READ=153); else more=(STUB_JUNK_READ=153); fi
  run LAND_ANSWERS="$many" "${more[@]}"
  exits 1
  body_is 154 "$body"
  [ "$(wc -l <"$dir/posts")" = 1 ] || note "a failed read posted or stopped the other pull request"
done
finish a-failed-read-skips-that-pull-request-and-fails-the-job

start
prepare failed-post
run LAND_ANSWERS="$many" STUB_FAIL_POST=153
exits 1
body_is 154 "$body"
finish a-failed-post-fails-the-job-and-keeps-the-other-answer

start
while IFS= read -r post; do
  jq -e --arg marker "$marker"$'\n' '.body | startswith($marker)' <<<"$post" >/dev/null \
    || note "a post lacks the report marker"
done < <(cat "$tmp/runs/"*/posts)
[ "$(cat "$tmp/runs/"*/posts | wc -l)" -gt 0 ] || note "no posts were observed"
finish every-post-starts-with-the-marker

merged_json="{\"kind\":\"merged\",\"main\":\"$main\"}"
landed="$marker"$'\n'"Landed $head on your /land. main is $main."
start
prepare closes
issue 509 open
issue 485 open
run LAND_PR=153 LAND_HEAD="$head" LAND_CLOSES='[509,485]' LAND_APPLIED="$merged_json"
exits 0
body_is 153 "$landed"
patched '509 485'
jq -e '.state == "closed" and .state_reason == "completed"' "$dir/issue-509.json" >/dev/null \
  || note "509: $(cat "$dir/issue-509.json")"
jq -se 'map(select(.args[2] == "PATCH")) | length == 2 and all(.[]; .token == "report-token")' \
  "$dir/calls" >/dev/null || note "the closes did not use the report token: $(cat "$dir/calls")"
run LAND_PR=153 LAND_HEAD="$head" LAND_CLOSES='[509,485]' LAND_APPLIED="$merged_json"
exits 0
patched '509 485'
finish a-merge-closes-each-open-issue-once
start
prepare closed-already
issue 509 closed
jq '.state_reason = "not_planned"' "$dir/issue-509.json" >"$dir/changed.json"
mv "$dir/changed.json" "$dir/issue-509.json"
run LAND_PR=153 LAND_HEAD="$head" LAND_CLOSES='[509]' LAND_APPLIED="$merged_json"
exits 0
patched ''
jq -e '.state_reason == "not_planned"' "$dir/issue-509.json" >/dev/null || note "the closed issue changed"
finish an-issue-closed-already-stays-as-it-is
start
for shape in pull other-repo other-number other-state; do
  prepare "not-closable-$shape"
  issue 485 open
  case $shape in
    pull) jq '.pull_request = {url: "x"}' "$dir/issue-485.json" >"$dir/changed.json" ;;
    other-repo) issue 485 open other/mitos; cp "$dir/issue-485.json" "$dir/changed.json" ;;
    other-number) jq '.number = 486' "$dir/issue-485.json" >"$dir/changed.json" ;;
    other-state) jq '.state = "locked"' "$dir/issue-485.json" >"$dir/changed.json" ;;
  esac
  mv "$dir/changed.json" "$dir/issue-485.json"
  issue 509 open
  run LAND_PR=153 LAND_HEAD="$head" LAND_CLOSES='[485,509]' LAND_APPLIED="$merged_json"
  exits 1
  patched '509'
  grep -qx 'land-report: #485 was not closed' "$dir/stderr" || note "$shape: $(cat "$dir/stderr")"
  body_is 153 "$landed"
done
finish a-pull-request-or-another-repositorys-issue-is-never-closed
start
for outcome in failed-job failed stopped refused skipped cancelled; do
  prepare "unmerged-$outcome"
  issue 509 open
  case $outcome in
    failed-job) more=(LAND_APPLY_RESULT=failure) ;;
    failed) more=(LAND_APPLIED='{"kind":"failed","status":"500"}') ;;
    stopped) more=(LAND_APPLIED='{"kind":"stopped","why":"digest"}') ;;
    refused) more=(LAND_APPLIED='{"kind":"refused","status":"409"}') ;;
    skipped | cancelled) more=(LAND_APPLY_RESULT="$outcome") ;;
  esac
  run LAND_PR=153 LAND_HEAD="$head" LAND_CLOSES='[509]' "${more[@]}"
  no_issue_call
  patched ''
done
prepare unmerged-junk-main
issue 509 open
run LAND_PR=153 LAND_HEAD="$head" LAND_CLOSES='[509]' LAND_APPLIED='{"kind":"merged","main":"x"}'
no_issue_call
prepare unmerged-answers-only
issue 509 open
run LAND_ANSWERS="$answers"
exits 0
no_issue_call
finish nothing-closes-unless-this-run-merged
start
prepare closes-unread
run LAND_PR=153 LAND_HEAD="$head" LAND_CLOSES=null LAND_APPLIED="$merged_json"
exits 1
body_is 153 "$landed"
no_issue_call
grep -qx 'land-report: the issues #153 closes were not read' "$dir/stderr" || note "stderr: $(cat "$dir/stderr")"
prepare closes-unread-unmerged
run LAND_PR=153 LAND_HEAD="$head" LAND_CLOSES=null LAND_APPLIED='{"kind":"stopped","why":"off"}'
exits 0
no_issue_call
finish unread-closes-fail-the-job-only-on-a-merge
start
for failure in read patch open-patch; do
  prepare "close-$failure"
  issue 509 open
  issue 485 open
  case $failure in
    read) more=(STUB_FAIL_ISSUE=509) ;;
    patch) more=(STUB_FAIL_PATCH=509) ;;
    open-patch) more=(STUB_OPEN_PATCH=509) ;;
  esac
  run LAND_PR=153 LAND_HEAD="$head" LAND_CLOSES='[509,485]' LAND_APPLIED="$merged_json" "${more[@]}"
  exits 1
  grep -qx 'land-report: #509 was not closed' "$dir/stderr" || note "$failure: $(cat "$dir/stderr")"
  jq -e '.state == "closed"' "$dir/issue-485.json" >/dev/null || note "$failure: the other issue stayed open"
  body_is 153 "$landed"
done
prepare close-missing
issue 485 open
run LAND_PR=153 LAND_HEAD="$head" LAND_CLOSES='[509,485]' LAND_APPLIED="$merged_json"
exits 1
patched '485'
finish a-failed-read-or-close-fails-the-job-and-keeps-the-others
start
for payload in '' '{}' 'not JSON' '[0]' '[1.5]' '["5"]' '[5,5]' '[10000000]' '[-1]' '[[5]]' \
  "$(jq -cn '[range(1;12)]')"; do
  prepare "bad-closes-${#payload}"
  run LAND_PR=153 LAND_HEAD="$head" LAND_CLOSES="$payload" LAND_APPLIED="$merged_json"
  exits 2
  no_call
done
for payload in '[]' null '[5]'; do
  prepare "closes-without-a-merge-${#payload}"
  run LAND_CLOSES="$payload" LAND_ANSWERS="$answers"
  exits 2
  no_call
done
prepare closes-cap
issue 1 open
run LAND_PR=153 LAND_HEAD="$head" LAND_CLOSES="$(jq -cn '[range(1;11)]')" LAND_APPLIED="$merged_json"
exits 1
patched '1'
finish malformed-closes-call-nothing

start
"$real" workflow pins "$root" || note "decoded workflow authority pins were refused"
finish report-holds-no-key

echo "$pass passed, $fail failed"
[ "$fail" = 0 ]
