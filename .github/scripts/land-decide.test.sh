#!/usr/bin/env bash
# shellcheck disable=SC2016
set -u

root=$(cd "$(dirname "$0")/../.." && pwd)
script=$root/.github/scripts/land-decide.sh
wf=$root/.github/workflows/land.yml
queue=$root/gate/land-fixtures/queue.json
command -v jq >/dev/null 2>&1 || { echo "FAIL jq is not installed"; exit 1; }
(cd "$root" && lake build mitos-gate >/dev/null) || { echo "FAIL lake build mitos-gate"; exit 1; }
real=$root/.lake/build/bin/mitos-gate
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

pass=0
fail=0
ok() { echo "ok   $1"; pass=$((pass + 1)); }
bad() {
  echo "FAIL $1"
  shift
  for l in "$@"; do echo "  | $l"; done
  fail=$((fail + 1))
}

clone=$tmp/clone
g() { git -C "$clone" -c user.name=test -c user.email=test@example.invalid -c commit.gpgsign=false "$@"; }
mkdir -p "$clone"
g init -q -b main
echo one >"$clone/a.txt"
g add -A
g commit -qm M1
m1=$(g rev-parse HEAD)
echo two >"$clone/a.txt"
g commit -qam R1
r1=$(g rev-parse HEAD)
r1tree=$(g rev-parse 'HEAD^{tree}')
g checkout -q --detach "$m1"
moved=2222222222222222222222222222222222222222
absent=eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee

mkdir -p "$tmp/bin"
cat >"$tmp/bin/gh" <<'EOF'
#!/usr/bin/env bash
printf '%s\n' "$*" >>"$STUB_LOG"
if [ $# = 2 ] && [ "$1" = api ] && [[ $2 =~ ^repos/owner/mitos/issues/([1-9][0-9]*)$ ]]; then
  n=${BASH_REMATCH[1]}
  case " ${STUB_ISSUE_FAIL:-} " in *" $n "*) echo '{"message":"Server Error","status":"500"}'; exit 1 ;; esac
  [ -f "$STUB_ISSUES/issue-$n.json" ] || { echo '{"message":"Not Found","status":"404"}'; exit 1; }
  exec cat "$STUB_ISSUES/issue-$n.json"
fi
[ $# = 4 ] && [ "$1" = api ] && [ "$3" = --jq ] || { echo "stub gh: unexpected call" >&2; exit 64; }
case "$2 $4" in
  "rate_limit .resources.core.remaining")
    [ -z "${STUB_BLOCK:-}" ] || mkdir -p -- "$STUB_BLOCK"
    if [ -n "${STUB_RATE_FAIL:-}" ]; then echo "gh: rate read failed" >&2; exit 1; fi
    echo "${STUB_LEFT:-5000}" ;;
  "repos/owner/mitos/branches/main .commit.sha")
    case ${STUB_AFTER:-same} in
      same) echo "$STUB_MAIN" ;;
      fail) echo '{"message":"Branch not found","status":"404"}'; echo 'gh: Branch not found (HTTP 404)' >&2; exit 1 ;;
      junk) echo 'not a commit' ;;
      *) echo "$STUB_AFTER" ;;
    esac ;;
  *) echo "stub gh: unexpected call" >&2; exit 64 ;;
esac
EOF
cat >"$tmp/fetch" <<'EOF'
#!/usr/bin/env bash
printf '%s\n' "$@" >"$STUB_FETCH_ARGS"
[ $# = 3 ] && mkdir -p -- "$3" || exit 2
echo '{"full_name":"owner/mitos","owner":{"login":"owner"}}' >"$3/repo.json"
[ -n "${STUB_NO_MAIN:-}" ] || jq -n --arg s "$STUB_MAIN" '{commit: {sha: $s}}' >"$3/main.json"
[ -z "${STUB_FETCH_ERR:-}" ] || printf '%s\n' "$STUB_FETCH_ERR" >&2
[ -z "${STUB_GATE_RUN:-}" ] || cp "$STUB_GATE_RUN" "$3/gate-run-153.json"
if [ -n "${STUB_MERGE_READS:-}" ]; then
  [ -n "${STUB_NO_OPEN:-}" ] || jq -n --arg body "${STUB_BODY-Closes #509}" \
    '[[{number: 152, body: "Closes #485"}, {number: 153, body: $body}]]' >"$3/open.json"
  for read_pr in 153 "${STUB_EXTRA_READ_PR:-153}"; do
    printf '%s\n' "$STUB_MERGE_READS" >"$3/comments-$read_pr.json"
    echo '[[]]' >"$3/review-comments-$read_pr.json"
    echo '[[]]' >"$3/reviews-$read_pr.json"
  done
fi
exit "${STUB_FETCH_CODE:-0}"
EOF
cat >"$tmp/gate" <<'EOF'
#!/usr/bin/env bash
case "$1" in
  snapshot)
    if [ "$STUB_SNAPSHOT" = fail ]; then
      echo "snapshot: the list of open pull requests is not of its route's shape" >&2
      exit 1
    fi
    if [ "$STUB_SNAPSHOT" = needs-main ] && [ ! -f "$2/main.json" ]; then
      echo "snapshot: the read of main is missing or not JSON" >&2
      exit 1
    fi
    cat "$STUB_SNAPSHOT_FILE"
    [ -z "${STUB_NOTES:-}" ] || printf '%s\n' "$STUB_NOTES" >&2 ;;
  land)
    [ -z "${STUB_DECISION:-}" ] || { cat "$STUB_DECISION"; exit; }
    shift; exec "$REAL_GATE" land "$@" ;;
  land-answers)
    [ -z "${STUB_ANSWERS:-}" ] || { cat "$STUB_ANSWERS"; exit; }
    shift; exec "$REAL_GATE" land-answers "$@" ;;
  land-closes) shift; exec "$REAL_GATE" land-closes "$@" ;;
  *) exit 64 ;;
esac
EOF
chmod +x "$tmp/bin/gh" "$tmp/fetch" "$tmp/gate"
mkdir -p "$tmp/issues"
issue() {
  jq -n --argjson n "$1" --arg s "$2" --arg u "https://api.github.com/repos/${3:-owner/mitos}" \
    '{number: $n, repository_url: $u, state: $s}' >"$tmp/issues/issue-$1.json"
}
issue 509 open
issue 485 open
issue 8 closed
issue 9 open other/mitos
issue 7 open
jq '. + {pull_request: {url: "x"}}' "$tmp/issues/issue-7.json" >"$tmp/issues/pull.json"
mv "$tmp/issues/pull.json" "$tmp/issues/issue-7.json"

jq -c '[.prs[] | .head, .ids[].sha, (.base.replay // empty)] as $short
  | def hex: explode | map("0123456789abcdef"[(. / 16 | floor):(. / 16 | floor) + 1]
      + "0123456789abcdef"[(. % 16):(. % 16) + 1]) | add;
  walk(if type == "string" and IN($short[]) then (hex + "0" * 40)[0:40] else . end)' "$queue" \
  >"$tmp/long.json" || { echo "FAIL the fixture's commits"; exit 1; }
expect=$(jq -r '.prs[0].ids[0].sha' "$tmp/long.json")
jq -c '{prs}' "$tmp/long.json" >"$tmp/queue.json"
want_queue=$("$real" land "$tmp/queue.json") || { echo "FAIL mitos-gate land on the fixture"; exit 1; }
jq -c --arg r "$r1" --arg x "$absent" '{prs}
  | .prs[0].base.replay = $r | .prs[0].ids[1].sha = $r
  | .prs[1].base.replay = $x | .prs[1].ids[1].sha = $x' "$tmp/long.json" >"$tmp/push.json"
jq -c '{prs: [{pr: 1}]}' -n >"$tmp/bad-snapshot.json"

calls=$tmp/calls.log
: >"$calls"
run() {
  local name=$1
  shift
  dir=$tmp/runs/$name
  rm -rf "$dir"
  mkdir -p "$dir"
  rec=$dir/out/record.json
  code=0
  (cd "$clone" && env -u LAND_EVENT -u LAND_EVENT_HEAD -u LAND_EVENT_CONCLUSION -u LAND_EVENT_PR \
    -u LAND_EVENT_COMMENT -u LAND_T0 -u LAND_REST_FLOOR -u MITOS_GATE -u SNAPSHOT_FETCH \
    PATH="$tmp/bin:$PATH" LAND_DIGEST_SCRIPT="$root/.github/scripts/land-digest.sh" MITOS_GATE="$tmp/gate" SNAPSHOT_FETCH="$tmp/fetch" REAL_GATE="$real" \
    STUB_LOG="$dir/gh.log" STUB_FETCH_ARGS="$dir/fetch.args" STUB_MAIN="$m1" STUB_ISSUES="$tmp/issues" \
    GITHUB_OUTPUT="$dir/outputs" STUB_SNAPSHOT=file STUB_SNAPSHOT_FILE="$tmp/queue.json" "$@" \
    "$script" owner/mitos 43 "$dir/out") >"$dir/stdout" 2>"$dir/stderr" || code=$?
  [ ! -f "$dir/gh.log" ] || cat "$dir/gh.log" >>"$calls"
}

problems=()
start() { problems=(); }
note() { problems+=("$@"); }
finish() { if [ ${#problems[@]} = 0 ]; then ok "$1"; else bad "$1" "${problems[@]}"; fi; }
exits() { [ "$code" = "$1" ] || note "exit $code, expected $1" "stderr: $(cat "$dir/stderr")"; }
has() {
  local f=$1
  shift
  if [ ! -f "$rec" ]; then note "no record.json"; return; fi
  [ "$(grep -c '' "$rec")" = 1 ] || note "the record is not one line"
  jq -e --arg tool "$m1" "$@" "$f" "$rec" >/dev/null 2>&1 || note "record fails: $f" "record: $(cat "$rec")"
}
full='keys_unsorted == ["v","trigger","read","main","mainAfter","mainAfterSaid","tool","cost","unread","outcome"]
  and .v == 1 and .tool == $tool
  and (.read | test("^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$"))
  and (.cost | keys_unsorted == ["setup","fetch","snapshot","decide","reads"]
    and all(.[]; type == "number" and . >= 0))'
decided='.outcome | keys_unsorted == ["kind","snapshot","decision","trees","notes"] and .kind == "decided"'

start
run decided
exits 0
has "$full"
has "$decided"
has '.trigger == {kind: "dispatch"} and .main == $m and .mainAfter == $m and .mainAfterSaid == []
  and .unread == [] and .cost.reads == 2' --arg m "$m1"
has '.outcome.decision == $d and .outcome.snapshot == $s[0] and .outcome.trees == []
  and .outcome.notes == []' --argjson d "$want_queue" --slurpfile s "$tmp/queue.json"
[ "$(cat "$dir/stdout")" = "$want_queue" ] || note "stdout: $(cat "$dir/stdout")" "want:   $want_queue"
[ "$(cat "$dir/fetch.args")" = "$(printf '%s\n' owner/mitos 43 "$dir/out/reads")" ] \
  || note "the fetch got: $(tr '\n' ' ' <"$dir/fetch.args")"
finish decided-on-the-land-fixture

start
run refused-fetch STUB_FETCH_CODE=2 STUB_FETCH_ERR="snapshot-fetch: the folder is not empty"
exits 1
has "$full"
has '.outcome == {kind: "refused", stage: "fetch", said: ["snapshot-fetch: the folder is not empty"]}
  and .unread == ["snapshot-fetch: the folder is not empty"]'
[ ! -e "$dir/out/snapshot.json" ] || note "the snapshot ran after a refused fetch"
grep -qx 'land-decide: refused at fetch' "$dir/stderr" || note "stderr: $(cat "$dir/stderr")"
finish refused-fetch-is-red

start
run refused-snapshot STUB_SNAPSHOT=fail
exits 1
has "$full"
has '.outcome == {kind: "refused", stage: "snapshot",
  said: ["snapshot: the list of open pull requests is not of its route'"'"'s shape"]} and .main == $m' \
  --arg m "$m1"
[ ! -e "$dir/out/decision.json" ] || note "land ran after a refused snapshot"
grep -qx 'land-decide: refused at snapshot' "$dir/stderr" || note "stderr: $(cat "$dir/stderr")"
finish refused-snapshot-is-red

start
run refused-land STUB_SNAPSHOT_FILE="$tmp/bad-snapshot.json"
exits 1
has "$full"
has '.outcome.kind == "refused" and .outcome.stage == "land" and (.outcome.said | length) == 1
  and (.outcome.said[0] | startswith("land: the snapshot is refused: "))'
finish refused-land-is-red

start
run unread-main STUB_NO_MAIN=1 STUB_SNAPSHOT=needs-main \
  STUB_FETCH_ERR="snapshot-fetch: the read of main failed"
exits 1
has "$full"
has '.main == "" and .mainAfter == $m and .unread == ["snapshot-fetch: the read of main failed"]
  and .cost.reads == 1
  and .outcome == {kind: "refused", stage: "snapshot", said: ["snapshot: the read of main is missing or not JSON"]}' \
  --arg m "$m1"
run unread-main-unchecked STUB_NO_MAIN=1
exits 1
has "$full"
has '.main == "" and .outcome == {kind: "refused", stage: "land", said: []}'
finish unread-main-is-red

start
run failed-reads STUB_FETCH_ERR=$'snapshot-fetch: the read of protection failed\nsnapshot-fetch: the read of stacks failed' \
  STUB_NOTES='snapshot: #153 holds: unread protection, stacks'
exits 0
has "$full"
has "$decided"
has '.unread == ["snapshot-fetch: the read of protection failed", "snapshot-fetch: the read of stacks failed"]
  and .outcome.notes == ["snapshot: #153 holds: unread protection, stacks"]'
[ "$(cat "$dir/stdout")" = "$want_queue"$'\n''snapshot: #153 holds: unread protection, stacks' ] \
  || note "stdout: $(cat "$dir/stdout")"
finish failed-reads-pass-through

start
run main-moved STUB_AFTER="$moved"
exits 0
has "$full"
has "$decided"
has '.main == $m and .mainAfter == $x and .mainAfterSaid == []' --arg m "$m1" --arg x "$moved"
finish main-moved-while-reading

start
run main-after-fails STUB_AFTER=fail
exits 0
has "$full"
has "$decided"
has '.main == $m and .mainAfter == ""
  and .mainAfterSaid == ["gh: Branch not found (HTTP 404)", "land-decide: the second read of main exited 1"]' \
  --arg m "$m1"
run main-after-junk STUB_AFTER=junk
exits 0
has "$decided"
has '.mainAfter == "" and .mainAfterSaid == ["land-decide: the second read of main gave no commit"]'
finish failed-second-read-of-main

start
run floor STUB_LEFT=299
exits 0
has 'keys_unsorted == ["v","trigger","read","tool","outcome"] and .v == 1 and .tool == $tool
  and .trigger == {kind: "dispatch"} and .outcome == {kind: "skipped", remaining: 299}'
[ ! -e "$dir/out/reads" ] || note "the fetch ran under the floor"
[ "$(cat "$dir/gh.log")" = "api rate_limit --jq .resources.core.remaining" ] \
  || note "gh calls: $(tr '\n' ';' <"$dir/gh.log")"
grep -qx 'land-decide: skipped, 299 REST calls left' "$dir/stdout" || note "stdout: $(cat "$dir/stdout")"
run at-floor STUB_LEFT=300
exits 0
has "$decided"
run floor-unread STUB_RATE_FAIL=1
exits 0
has "$decided"
run floor-set STUB_LEFT=999 LAND_REST_FLOOR=1000
has '.outcome == {kind: "skipped", remaining: 999}'
finish rate-floor-skips

start
for bad_env in \
  "LAND_EVENT=workflow_run|LAND_EVENT_HEAD=\$(id)|LAND_EVENT_CONCLUSION=success" \
  "LAND_EVENT=workflow_run|LAND_EVENT_HEAD=$r1|LAND_EVENT_CONCLUSION=success; id" \
  "LAND_EVENT=workflow_run|LAND_EVENT_HEAD=$r1|LAND_EVENT_CONCLUSION=" \
  "LAND_EVENT=workflow_run|LAND_EVENT_HEAD=${r1^^}|LAND_EVENT_CONCLUSION=success" \
  "LAND_EVENT=issue_comment|LAND_EVENT_PR=12 |LAND_EVENT_COMMENT=34" \
  "LAND_EVENT=issue_comment|LAND_EVENT_PR=12|LAND_EVENT_COMMENT=34\"}" \
  "LAND_EVENT=issue_comment|LAND_EVENT_PR=012|LAND_EVENT_COMMENT=34" \
  "LAND_EVENT=pull_request_target"; do
  IFS='|' read -r -a vars <<<"$bad_env"
  run bad-event "${vars[@]}"
  exits 2
  [ ! -e "$rec" ] || note "a record for [$bad_env]"
  [ ! -s "$dir/gh.log" ] || note "gh was called for [$bad_env]"
  grep -qx 'land-decide: the trigger is not one this script records' "$dir/stderr" \
    || note "stderr for [$bad_env]: $(cat "$dir/stderr")"
done
finish bad-event-text-is-refused

start
run t-push STUB_LEFT=0 LAND_EVENT=push
has '.trigger == {kind: "mainMoved"}'
run t-run STUB_LEFT=0 LAND_EVENT=workflow_run LAND_EVENT_HEAD="$r1" LAND_EVENT_CONCLUSION=startup_failure
has '.trigger == {kind: "gateDone", head: $h, conclusion: "startup_failure"}' --arg h "$r1"
run t-comment STUB_LEFT=0 LAND_EVENT=issue_comment LAND_EVENT_PR=12 LAND_EVENT_COMMENT=6877066338
has '.trigger == {kind: "comment", pr: 12, id: 6877066338}'
run t-dispatch STUB_LEFT=0 LAND_EVENT=workflow_dispatch
has '.trigger == {kind: "dispatch"}'
finish each-event-has-its-trigger

start
for kind in skipped decided refused; do
  case $kind in
    skipped) more=(STUB_LEFT=0) ;;
    decided) more=() ;;
    refused) more=(STUB_SNAPSHOT=fail) ;;
  esac
  run "unwritten-$kind" STUB_BLOCK="$tmp/runs/unwritten-$kind/out/record.json" "${more[@]}"
  exits 1
  [ -d "$rec" ] || note "$kind: the record path is not the blocking folder"
  grep -qx 'land-decide: the record was not written' "$dir/stderr" \
    || note "$kind: stderr: $(cat "$dir/stderr")"
  [ ! -s "$dir/stdout" ] || [ "$kind" = skipped ] || note "$kind: printed a decision: $(cat "$dir/stdout")"
done
finish an-unwritten-record-is-red

start
run push-plan STUB_SNAPSHOT_FILE="$tmp/push.json"
exits 0
has "$decided"
has '.outcome.decision.plan == {kind: "idle"}
  and .outcome.trees == [{commit: $r, tree: $t}]' --arg r "$r1" --arg t "$r1tree"
grep -qx 'plan=' "$dir/outputs" || note "outputs: $(cat "$dir/outputs")"
[ ! -e "$dir/out/replay.bundle" ] || note "a snapshot with no main made a bundle"
finish a-snapshot-without-main-writes-nothing-and-records-its-tree

h=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
jq -c --arg h "$h" --arg m "$m1" '{prs:[.prs[0]]} | .prs[0] |= (.head=$h | .base={kind:"current"} |
  .pushes=[] | .ids=[{sha:$h,id:"a"}] | .words[0].about=$h |
  .verdicts |= map(.head=$h)) | .main = $m' "$queue" >"$tmp/merge.json"
bundle_heads() { git -C "$clone" bundle list-heads "$dir/out/replay.bundle" 2>/dev/null; }
reject_wrong_front() {
  local label=$1
  shift
  jq '.next = 155' "$dir/out/decision.json" >"$tmp/different-front.json"
  run "$label" "$@" STUB_DECISION="$tmp/different-front.json"
  exits 1
  [ ! -s "$dir/outputs" ] || note "$label wrote outputs"
}
start
jq -c --arg m "$m1" '. + {main: $m}' "$tmp/push.json" >"$tmp/push-onto.json"
run push-onto STUB_SNAPSHOT_FILE="$tmp/push-onto.json"
exits 0
want_plan=$(jq -cn --arg e "$expect" --arg r "$r1" --arg m "$m1" \
  '{expect: $e, kind: "push", onto: $m, pr: 153, replay: $r}')
grep -qx "plan=$want_plan" "$dir/outputs" || note "outputs: $(cat "$dir/outputs")"
[ "$(bundle_heads)" = "$r1 refs/land/replay" ] || note "the bundle's heads: $(bundle_heads)"
git -C "$clone" bundle verify -q "$dir/out/replay.bundle" >/dev/null 2>&1 || note "the bundle does not verify on onto"
{ git init -q --bare "$dir/empty.git" && ! git -C "$dir/empty.git" bundle verify -q "$dir/out/replay.bundle" \
  >/dev/null 2>&1; } || note "the bundle carries onto too"
finish a-push-plan-on-onto-bundles-only-the-replay

start
reject_wrong_front push-for-another-front STUB_SNAPSHOT_FILE="$tmp/push-onto.json"
[ ! -e "$dir/out/replay.bundle" ] || note "a plan for another front made a replay bundle"
finish a-push-must-name-the-front

start
g commit -q --allow-empty -m M2
m2=$(g rev-parse HEAD)
g checkout -q --detach "$m1"
for case in "aside:$m2" "unknown:$absent"; do
  jq -c --arg m "${case#*:}" '. + {main: $m}' "$tmp/push.json" >"$tmp/push-off.json"
  run "push-${case%%:*}" STUB_SNAPSHOT_FILE="$tmp/push-off.json"
  exits 1
  has "$decided"
  [ ! -s "$dir/outputs" ] || note "${case%%:*}: a push off onto wrote outputs"
  [ ! -e "$dir/out/replay.bundle" ] || note "${case%%:*}: a push off onto made a bundle"
done
finish a-replay-not-built-on-onto-is-not-handed-on

rerun_run() {
  printf '%s\n' "$1" >"$tmp/gate-run.json"
  run "$2" STUB_SNAPSHOT_FILE="$tmp/rerun.json" STUB_GATE_RUN="$tmp/gate-run.json"
}
start
jq -c '.prs[0].gate = "cancelled"' "$tmp/merge.json" >"$tmp/rerun.json"
rerun_run "$(jq -cn --arg h "$h" '{id: 901, run_attempt: 2, status: "completed", conclusion: "cancelled", head_sha: $h}')" rerun
exits 0
grep -qx "plan=$(jq -cn --arg h "$h" '{head: $h, kind: "rerun", pr: 153, run: 901, attempt: 2}')" "$dir/outputs" \
  || note "outputs: $(cat "$dir/outputs")"
grep -qx 'pr=' "$dir/outputs" || note "a re-run handed on a merge"
finish a-rerun-plan-names-the-run-and-the-attempt-it-read

start
reject_wrong_front rerun-for-another-front STUB_SNAPSHOT_FILE="$tmp/rerun.json" STUB_GATE_RUN="$tmp/gate-run.json"
finish a-rerun-must-name-the-front

start
for bad in '.status = "in_progress"' '.conclusion = "failure"' '.head_sha = $x' '.id = "901"' \
  '.run_attempt = 0' 'del(.id)'; do
  rerun_run "$(jq -cn --arg h "$h" --arg x "$absent" '{id: 901, run_attempt: 1, status: "completed",
    conclusion: "cancelled", head_sha: $h} | '"$bad")" rerun-bad
  exits 1
  [ ! -s "$dir/outputs" ] || note "$bad: wrote outputs"
done
run rerun-unread STUB_SNAPSHOT_FILE="$tmp/rerun.json"
exits 1
[ ! -s "$dir/outputs" ] || note "an unread run wrote outputs"
finish a-rerun-the-run-read-does-not-allow-is-not-handed-on

start
echo '{"prs":[]}' >"$tmp/idle.json"
run idle STUB_SNAPSHOT_FILE="$tmp/idle.json"
exits 0
grep -qx 'plan=' "$dir/outputs" || note "outputs: $(cat "$dir/outputs")"
finish an-idle-plan-hands-on-no-plan

start
"$real" land "$tmp/push-onto.json" >"$tmp/push-decision.json" || note "the push decision"
for bad in '.plan.extra = 1' '.plan.expect = "aaa"' '.plan.kind = "close"' '.plan.pr = 0' \
  '.plan.onto = "main"' 'del(.plan.onto)' '.plan = {kind: "idle", pr: 153}' '.plan.replay = ($r + "\nx")'; do
  jq -c --arg r "$r1" "$bad" "$tmp/push-decision.json" >"$tmp/decision.json"
  run bad-plan STUB_SNAPSHOT_FILE="$tmp/push-onto.json" STUB_DECISION="$tmp/decision.json"
  exits 1
  [ ! -s "$dir/outputs" ] || note "$bad: wrote outputs"
done
finish a-malformed-plan-is-not-handed-on

read_comments='[[{"id":450,"user":{"login":"owner"},"created_at":"2026-11-14T08:00:00Z","updated_at":"2026-11-14T08:00:00Z","body":"/land"}]]'
start
run merge-outputs STUB_SNAPSHOT_FILE="$tmp/merge.json" STUB_MERGE_READS="$read_comments"
exits 0
want_answers=$("$real" land-answers "$tmp/merge.json")
digest=$("$root/.github/scripts/land-digest.sh" "$dir/out/reads/comments-153.json" \
  "$dir/out/reads/review-comments-153.json" "$dir/out/reads/reviews-153.json")
[ "$(cat "$dir/outputs")" = "$(printf 'pr=153\nhead=%s\napproval=450\ndigest=%s\nrequires_spec=false\nanswers=%s\ncloses=[509]\nplan=%s' \
  "$h" "$digest" "$(jq -c .answers <<<"$want_answers")" \
  "$(jq -cn --arg h "$h" --arg m "$m1" '{head: $h, kind: "merge", onto: $m, pr: 153}')")" ] \
  || note "outputs: $(cat "$dir/outputs")"
finish decide-outputs-on-a-merge-plan

start
jq '.prs[0] |= (.paths = ["ordinary.txt"] | del(.author) | .verdicts = [] | .delegates = []
      | .words[0].approves = false)
  | .ordinary = [{pr:153, head:.prs[0].head, base:.main, owner:450, review:449,
      reviewedHead:.prs[0].head, reviewedBase:.main, binding:("b" * 64)}]
  | .prs = [(.prs[0] | .pr = 154 | .words[0].said = 902), .prs[0]]
  | .ordinary = [(.ordinary[0] | .pr = 154 | .owner = 451 | .binding = ("c" * 64)), .ordinary[0]]' \
  "$tmp/merge.json" >"$tmp/ordinary.json"
run ordinary-front STUB_SNAPSHOT_FILE="$tmp/ordinary.json" STUB_MERGE_READS="$read_comments"
exits 0
has '.outcome.decision | .next == 153 and .plan.kind == "merge" and .ordinary.owner == 450'
[ "$(cat "$dir/outputs")" = $'answers=[]\nplan=' ] || note "ordinary handoff: $(cat "$dir/outputs")"
cp "$dir/out/decision.json" "$tmp/ordinary-decision.json"
for changed in 'del(.ordinary)' '.ordinary.binding = ("c" * 64)' '.ordinary.pr += 1' \
  '.ordinary.owner += 1' '.ordinary.review -= 1' '.ordinary.head = .ordinary.base' \
  '.ordinary.base = .ordinary.head' '.ordinary.reviewedHead = .ordinary.base' \
  '.ordinary.reviewedBase = .ordinary.head'; do
  jq "$changed" "$tmp/ordinary-decision.json" >"$tmp/disagrees.json"
  run changed-binding STUB_SNAPSHOT_FILE="$tmp/ordinary.json" STUB_MERGE_READS="$read_comments" \
    STUB_DECISION="$tmp/disagrees.json"
  exits 1
  [ ! -s "$dir/outputs" ] || note "$changed: wrote outputs"
done
finish ordinary-handoff-requires-the-selected-snapshot-binding

start
jq --slurpfile protected "$tmp/merge.json" '.ordinary = [.ordinary[0]] | .prs[1] = $protected[0].prs[0]' \
  "$tmp/ordinary.json" >"$tmp/mixed.json"
run protected-front STUB_SNAPSHOT_FILE="$tmp/mixed.json" STUB_MERGE_READS="$read_comments"
exits 0
has '.outcome.decision | .next == 153 and .plan.kind == "merge" and .ordinary == null'
grep -qx 'approval=450' "$dir/outputs" || note "missing protected approval"
sed -n 's/^plan=//p' "$dir/outputs" | jq -e '.kind == "merge" and .pr == 153' >/dev/null \
  || note "missing protected plan"
jq --slurpfile mixed "$tmp/mixed.json" '.ordinary = $mixed[0].ordinary[0]' "$dir/out/decision.json" >"$tmp/disagrees.json"
reject_wrong_front merge-for-another-front STUB_SNAPSHOT_FILE="$tmp/mixed.json" STUB_MERGE_READS="$read_comments"
run neighboring-binding STUB_SNAPSHOT_FILE="$tmp/mixed.json" STUB_MERGE_READS="$read_comments" \
  STUB_DECISION="$tmp/disagrees.json"
exits 1
[ ! -s "$dir/outputs" ] || note "a protected front with a neighboring binding wrote outputs"
finish protected-handoff-selects-the-front-in-a-mixed-queue

start
jq --arg r "$r1" '.me = {provider:"claude", name:"orchestrator"} | .pr = 155
  | .prs += [(.prs[1] | .pr = 155 | .words[0].said = 904)]
  | .prs[1] |= (.base = {kind:"clean", replay:$r} | .ids += [{sha:$r,id:.ids[0].id}]
    | .words += [(.words[0] | .said = 906)])' "$tmp/mixed.json" >"$tmp/mixed-replay.json"
run mixed-replay STUB_SNAPSHOT_FILE="$tmp/mixed-replay.json"
exits 0
has '.outcome.decision | .next == 153 and .step == {kind:"wait", ahead:153}
  and .plan == {kind:"push", pr:153, expect:$head, replay:$replay, onto:$base}' \
  --arg head "$h" --arg replay "$r1" --arg base "$m1"
waits_for() {
  jq -e --argjson pr "$1" --arg target "$2" \
    'any(.answers[]; .pr == $pr and (.line | endswith("waiting for " + $target + ".")))' \
    "$dir/out/answers.json" >/dev/null || note "#$1 did not report waiting for $2"
}
waits_for 153 'the replay'
waits_for 155 '#153 to land first'
[ "$(bundle_heads)" = "$r1 refs/land/replay" ] || note "missing replay for the oldest owner"
finish mixed-owner-fifo-compares-every-protected-entry-before-planning-a-replay

for waiting in gate replay; do
  start
  case "$waiting" in
    gate) change='.gate = "pending"' ;;
    replay) change='.base = {kind:"clean", replay:$r} | .ids += [{sha:$r,id:.ids[0].id}]' ;;
  esac
  jq --arg r "$r1" ".prs[2] |= ($change)" "$tmp/mixed-replay.json" >"$tmp/mixed-follower.json"
  run "mixed-follower-$waiting" STUB_SNAPSHOT_FILE="$tmp/mixed-follower.json"
  exits 0
  has '.outcome.decision | .next == 153 and .step == {kind:"wait", ahead:153}
    and .plan == {kind:"push", pr:153, expect:$head, replay:$replay, onto:$base}' \
    --arg head "$h" --arg replay "$r1" --arg base "$m1"
  waits_for 155 '#153 to land first'
  finish "protected-follower-awaiting-its-own-$waiting-waits-for-the-fifo-front"
done

start
jq --arg r "$r1" '.prs[1] |= (.pushes = [{byUpdater:true,before:.head,after:$r}]
  | .head = $r | .base = {kind:"current"} | .gate = "pending")' \
  "$tmp/mixed-replay.json" >"$tmp/mixed-pending.json"
run mixed-pending STUB_SNAPSHOT_FILE="$tmp/mixed-pending.json"
exits 0
has '.outcome.decision | .next == 153 and .plan == {kind:"idle"} and .step.ahead == 153'
waits_for 153 gate
waits_for 155 '#153 to land first'
jq '.prs[1].gate = "success"' "$tmp/mixed-pending.json" >"$tmp/mixed-checked.json"
repeat_reads=$(jq -c --arg h "$h" '.[0][0].body = ("/land " + $h)
  | .[0] += [(.[0][0] | .id = 453)]' <<<"$read_comments")
run mixed-checked STUB_SNAPSHOT_FILE="$tmp/mixed-checked.json" STUB_MERGE_READS="$repeat_reads"
exits 0
has '.outcome.decision | .next == 153 and .plan == {kind:"merge", pr:153, head:$r, onto:$base}' \
  --arg r "$r1" --arg base "$m1"
grep -qx 'approval=453' "$dir/outputs" || note "merge handoff lost the newest valid approval"
waits_for 155 '#153 to land first'
jq -e 'all(.answers[]; .pr != 153)' "$dir/out/answers.json" >/dev/null || note "merging PR got a waiting answer"
finish checked-replay-keeps-first-place-and-pins-the-merge-to-the-fresh-head

for block in conflict contentChanged held adverse; do
  start
  case "$block" in
    conflict) change='.base = {kind:"conflict"}' ;;
    contentChanged) change='.ids[1].id = "changed"' ;;
    held) change='.words += [{kind:"ownerHold",said:908}]' ;;
    adverse) change='.verdicts[0].result = "fail"' ;;
  esac
  jq ".prs[1] |= ($change)" "$tmp/mixed-replay.json" >"$tmp/blocked-front.json"
  run "mixed-$block" STUB_SNAPSHOT_FILE="$tmp/blocked-front.json"
  exits 0
  has '.outcome.decision | .next == 154 and .ordinary.pr == 154 and .step == {kind:"wait", ahead:154}'
  waits_for 155 '#154 to land first'
  grep -qx 'plan=' "$dir/outputs" || note "ordinary candidate released a privileged plan"
  [ ! -e "$dir/out/replay.bundle" ] || note "blocked front produced a replay bundle"
  finish "mixed-$block-front-yields-to-the-next-owner-and-the-report-agrees"
done

start
jq '.prs[0].rest = false' "$tmp/mixed-replay.json" >"$tmp/inactive-ordinary.json"
run inactive-ordinary STUB_SNAPSHOT_FILE="$tmp/inactive-ordinary.json" STUB_MERGE_READS="$read_comments" \
  STUB_EXTRA_READ_PR=155
exits 0
has '.outcome.decision | .next == 155 and .plan.pr == 155 and .plan.kind == "merge"'
waits_for 153 '#155 to land first'
finish an-inactive-ordinary-pin-preserves-the-existing-protected-queue

closes_are() {
  [ "$(sed -n 's/^closes=//p' "$dir/outputs")" = "$1" ] || note "closes: $(sed -n 's/^closes=//p' "$dir/outputs"), expected $1"
}
issue_reads() {
  [ "$(sed -n 's|^api repos/owner/mitos/issues/||p' "$dir/gh.log" | paste -sd ' ')" = "$1" ] \
    || note "issue reads: $(sed -n 's|^api repos/owner/mitos/issues/||p' "$dir/gh.log" | paste -sd ' '), expected $1"
}
start
run closes-follow-each-read STUB_SNAPSHOT_FILE="$tmp/merge.json" STUB_MERGE_READS="$read_comments" \
  STUB_BODY=$'Closes #509, fixes #7, fixes #8, fixes #9, closes #404\nResolves owner/mitos#485.\nPart of #11\nCloses other/mitos#12'
exits 0
closes_are '[509,485]'
issue_reads '509 7 8 9 404 485'
grep -qx 'pr=153' "$dir/outputs" || note "outputs: $(cat "$dir/outputs")"
finish closes-are-the-named-open-issues-of-this-repository
start
jq '. + {protectedByLabel:[153]}' "$tmp/merge.json" >"$tmp/label-route.json"
run label-route STUB_SNAPSHOT_FILE="$tmp/label-route.json" STUB_MERGE_READS="$read_comments"
exits 0
if ! sed -n 's/^plan=//p' "$dir/outputs" | jq -e '.kind == "merge" and .requiresLabel == true' >/dev/null; then
  note "the mutable path classification was not pinned"
fi
finish protects-a-route-that-depends-on-the-spec-approved-label

start
run closes-none STUB_SNAPSHOT_FILE="$tmp/merge.json" STUB_MERGE_READS="$read_comments" STUB_BODY='Part of #509'
exits 0
closes_are '[]'
issue_reads ''
run closes-eleven STUB_SNAPSHOT_FILE="$tmp/merge.json" STUB_MERGE_READS="$read_comments" \
  STUB_BODY="$(printf 'Closes #%s\n' 1 2 3 4 5 6 7 8 9 10 11)"
exits 0
closes_are '[]'
issue_reads ''
finish a-body-that-names-none-closes-none
start
run closes-read-fails STUB_SNAPSHOT_FILE="$tmp/merge.json" STUB_MERGE_READS="$read_comments" \
  STUB_BODY='Closes #509, closes #485' STUB_ISSUE_FAIL=485
exits 0
closes_are null
grep -qx 'land-decide: the issues #153 closes were not read' "$dir/stderr" || note "stderr: $(cat "$dir/stderr")"
{ grep -qx 'pr=153' "$dir/outputs" && grep -qx 'approval=450' "$dir/outputs"; } || note "outputs: $(cat "$dir/outputs")"
run closes-unlisted STUB_SNAPSHOT_FILE="$tmp/merge.json" STUB_MERGE_READS="$read_comments" STUB_NO_OPEN=1
exits 0
closes_are null
issue_reads ''
grep -qx 'pr=153' "$dir/outputs" || note "outputs: $(cat "$dir/outputs")"
finish a-failed-read-hands-on-unread-closes-and-the-merge
start
jq -cn --arg h "$h" '{merge:{pr:999,head:$h,approval:450,requiresSpec:false},answers:[]}' >"$tmp/wrong-pr.json"
run wrong-pr STUB_SNAPSHOT_FILE="$tmp/merge.json" STUB_MERGE_READS="$read_comments" STUB_EXTRA_READ_PR=999 STUB_ANSWERS="$tmp/wrong-pr.json"
exits 1
[ ! -s "$dir/outputs" ] || note "wrong PR wrote outputs"
finish merge-with-wrong-pr-is-refused
start
jq -cn --arg h "$absent" '{merge:{pr:153,head:$h,approval:450,requiresSpec:false},answers:[]}' >"$tmp/wrong-head.json"
run wrong-head STUB_SNAPSHOT_FILE="$tmp/merge.json" STUB_MERGE_READS="$read_comments" STUB_ANSWERS="$tmp/wrong-head.json"
exits 1
[ ! -s "$dir/outputs" ] || note "wrong head wrote outputs"
finish merge-with-wrong-head-is-refused
start
for file in "$tmp/queue.json" "$tmp/push.json"; do
  run no-merge STUB_SNAPSHOT_FILE="$file"
  exits 0
  if grep -qx 'pr=' "$dir/outputs" && grep -qx 'head=' "$dir/outputs" && grep -qx 'approval=' "$dir/outputs" \
    && grep -qx 'digest=' "$dir/outputs" && grep -qx 'requires_spec=' "$dir/outputs" \
    && grep -q '^answers=\[' "$dir/outputs" && grep -qx 'closes=' "$dir/outputs" \
    && grep -qx 'plan=' "$dir/outputs"; then :
  else note "nonmerge handoff: $(cat "$dir/outputs")"; fi
done
finish no-merge-hands-nothing-to-apply
start
echo '{"merge":{"pr":999,"head":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa","approval":450,"requiresSpec":false},"answers":[]}' >"$tmp/wrong.json"
run disagree STUB_ANSWERS="$tmp/wrong.json"
exits 1
[ ! -s "$dir/outputs" ] || note "disagreement wrote outputs"
echo '{"answers":[]}' >"$tmp/wrong.json"
run missing STUB_ANSWERS="$tmp/wrong.json"
exits 1
[ ! -s "$dir/outputs" ] || note "missing key wrote outputs"
finish land-and-land-answers-disagree-is-refused
start
run missing-reads STUB_SNAPSHOT_FILE="$tmp/merge.json"
exits 1
has "$decided"
[ ! -s "$dir/outputs" ] || note "missing reads wrote outputs"
finish a-merge-without-its-reads-is-not-handed-on
start
jq -n '{merge:null,answers:[{pr:1,line:("x" * 65537),body:"x"}]}' >"$tmp/large.json"
run answer-cap STUB_ANSWERS="$tmp/large.json" STUB_SNAPSHOT_FILE="$tmp/push.json"
exits 1
has "$decided"
[ ! -s "$dir/outputs" ] || note "large answers wrote outputs"
finish answers-over-the-cap-are-refused
for answer_count in 100 101; do
  start
  count_marker=$(sed -n "s/^marker='\(.*\)'$/\1/p" "$root/.github/scripts/land-report.sh")
  [ -n "$count_marker" ] || note "the report marker is missing"
  jq -cn --arg h "$h" --arg m "$count_marker" --argjson n "$answer_count" \
    '{merge:{pr:153,head:$h,approval:450,requiresSpec:false},
      answers:[range(1; $n + 1) | {pr:.,line:"answer",body:($m + "\nanswer")}]}' \
    >"$tmp/answers-$answer_count.json"
  [ "$(wc -c <"$tmp/answers-$answer_count.json")" -lt 65536 ] || note "count fixture exceeds the byte cap"
  run "answer-count-$answer_count" STUB_SNAPSHOT_FILE="$tmp/merge.json" STUB_MERGE_READS="$read_comments" \
    STUB_ANSWERS="$tmp/answers-$answer_count.json"
  has "$decided"
  if [ "$answer_count" = 100 ]; then
    exits 0
    sed -n 's/^answers=//p' "$dir/outputs" | jq -e 'length == 100' >/dev/null \
      || note "the valid 100-answer list was not handed on"
    finish answers-at-the-count-cap-are-handed-on
  else
    exits 1
    [ ! -s "$dir/outputs" ] || note "101 answers wrote outputs"
    finish answers-over-the-count-cap-are-refused
  fi
done
start
"$real" land-answers "$tmp/queue.json" >"$tmp/answers.json"
marker=$(sed -n "s/^marker='\(.*\)'$/\1/p" "$root/.github/scripts/land-report.sh")
marker_matches='$m != "" and (.answers | length > 0) and all(.answers[]; .body | startswith($m + "\n"))'
jq -e --arg m "$marker" "$marker_matches" "$tmp/answers.json" >/dev/null \
  || note "the marker differs"
! jq -e --arg m '' "$marker_matches" "$tmp/answers.json" >/dev/null || note "an empty marker passed"
printf '{"answers":[]}\n' >"$tmp/empty-answers.json"
! jq -e --arg m "$marker" "$marker_matches" "$tmp/empty-answers.json" >/dev/null || note "empty answers passed"
finish the-marker-is-the-reports

joined=$(sed -e ':a' -e '/\\$/N; s/\\\n//; ta' "$script")

start
"$real" workflow pins "$root" || note "decoded workflow authority pins were refused"
gh_lines=$(grep -wE 'gh' <<<"$joined" | grep -vE '^for tool in ')
[ "$(grep -c '' <<<"$gh_lines")" = 3 ] || note "land-decide.sh does not make exactly three gh calls"
while IFS= read -r l; do
  grep -qF -e 'gh api rate_limit --jq .resources.core.remaining ' \
    -e 'gh api "repos/$repo/branches/main" --jq .commit.sha ' \
    -e 'gh api "repos/$repo/issues/$n" 2>>' <<<"$l" \
    || note "a gh call that is not one of the three reads: [$l]"
  ! grep -qE -- '(^|[[:space:]])(-X|-f|-F|--method|--field|--raw-field|--input)([[:space:]=]|$)' <<<"$l" \
    || note "a gh call with a write flag: [$l]"
done <<<"$gh_lines"
! grep -nwE 'curl|wget' "$script" || note "land-decide.sh names curl or wget"
git_calls=$(grep -vE '^for tool in ' <<<"$joined" | grep -oE '(^|[^[:alnum:]_.-])git [a-z][a-z-]*( [a-z-]+)?' \
  | sed 's/^[^g]*//' | sort -u | paste -sd '|')
[ "$git_calls" = 'git bundle create|git bundle list-heads|git merge-base --is-ancestor|git rev-parse --verify|git update-ref refs' ] \
  || note "land-decide.sh runs git beyond reading and bundling the replay: $git_calls"
bad_calls=$(grep -vxE 'api rate_limit --jq \.resources\.core\.remaining|api repos/owner/mitos/branches/main --jq \.commit\.sha|api repos/owner/mitos/issues/[1-9][0-9]*' "$calls")
[ -z "$bad_calls" ] || note "the stub gh saw other calls:" "$bad_calls"
[ -s "$calls" ] || note "the stub gh saw no call"
finish holds-no-key


placement_refused() {
  local name=$1 file=$2 reason=$3 line=${4:-} status=0
  "$real" workflow placement "$file" >"$tmp/placement.out" 2>"$tmp/placement.err" || status=$?
  [ "$status" = 1 ] || note "$name: exit $status, expected 1"
  [ ! -s "$tmp/placement.out" ] || note "$name: unexpected stdout"
  grep -qF -- "$reason" "$tmp/placement.err" || note "$name: wrong refusal: $(cat "$tmp/placement.err")"
  if [ -n "$line" ]; then
    grep -qF -- "$file:$line: refused" "$tmp/placement.err" \
      || note "$name: wrong source line: $(cat "$tmp/placement.err")"
  fi
}


start
"$real" workflow placement "$wf" || note "workflow placement was refused"
finish filter-pins

base_lines=$(wc -l <"$wf")

start
cat >"$tmp/output-scopes.yml" <<'YAML'
env:
  INPUT: ${{ needs.decide.outputs.head }}
jobs:
  check:
    if: >-
      needs.decide.outputs.pr != ''
    env:
      INPUT: ${{ needs.decide.outputs.head }}
    steps:
      - name: Pass outputs as data
        env:
          INPUT: >-
            ${{ needs.decide.outputs.head }}
        run: check
YAML
"$real" workflow placement "$tmp/output-scopes.yml" || note "env values or a multiline job if were refused"
scope_fixture=0
for snippet in \
  '        name: ${{ needs.decide.outputs.pr }}' \
  "        if: needs.decide.outputs.pr != ''" \
  '        with:
          script: |
            console.log("${{ needs.decide.outputs.answers }}");' \
  '        with:
          script: |
            console.log("${{ needs .decide.outputs.head }}");' \
  '        with:
          script: |
            console.log("${{ needs.decide
              .outputs.head }}");' \
  '        name: >-
          ${{ needs.decide
            .outputs.pr }}' \
  '        name: |-
          # ${{ needs.decide.outputs.head }}' \
  '        name: |2- # name
          # ${{ needs.decide.outputs.head }}' \
  '        name: "Prefix
          # ${{ needs.decide.outputs.head }}"' \
  "        name: \${{ Needs [ 'decide' ] .Outputs.head }}" \
  '        with:
          script: |
            const text = `
              env:
                INPUT: ${{ needs.decide.outputs.head }}
            `;'; do
  cat "$wf" >"$tmp/output-unsafe.yml"
  printf '\n  placement-fixture:\n    steps:\n      - run: check\n%s\n' "$snippet" >>"$tmp/output-unsafe.yml"
  scope_fixture=$((scope_fixture + 1))
  reason='rule N'
  relative=5
  case $scope_fixture in
    3 | 4 | 5 | 11) relative=6 ;;
    8) reason='block indentation indicator' ;;
  esac
  placement_refused "output-scope-$scope_fixture" "$tmp/output-unsafe.yml" "$reason" "$((base_lines + relative))"
done
[ "$scope_fixture" = 11 ] || note "expected 11 original output-scope fixtures"
finish output-scope-fixtures

start
cat >"$tmp/quoted-safe.yml" <<'YAML'
jobs:
  check:
    if: "needs.decide.outputs.pr != ''"
    env:
      INPUT: '${{ needs.decide.outputs.head }}'
    steps:
      - run: echo "shell quotes"
      - run: echo , "unfinished
      - name: Keep { "quote
        run: echo 'a [ "b'
      - run: "echo \"shell\"" # "unclosed comment
      - run: 'echo ''shell'''
      - env:
          INPUT: |
            "unclosed block text
        with:
          script: |
            const text = "unclosed block text
YAML
"$real" workflow placement "$tmp/quoted-safe.yml" || note "single-line quotes or quotes in plain/block scalars were refused"
quoted_fixture=0
: >"$tmp/quoted-unsafe.yml"
while IFS= read -r line; do
  if [ "$line" = --- ]; then
    quoted_fixture=$((quoted_fixture + 1))
    cat "$wf" >"$tmp/quoted-mutation.yml"
    if [ "$quoted_fixture" = 12 ]; then
      printf '\n  placement-fixture:\n    env:\n' >>"$tmp/quoted-mutation.yml"
      sed '1d; s/^/    /' "$tmp/quoted-unsafe.yml" >>"$tmp/quoted-mutation.yml"
    else
      printf '\n  placement-fixture:\n' >>"$tmp/quoted-mutation.yml"
      tail -n +3 "$tmp/quoted-unsafe.yml" >>"$tmp/quoted-mutation.yml"
    fi
    if [ "$quoted_fixture" = 12 ]; then
      "$real" workflow placement "$tmp/quoted-mutation.yml" || note "multiline quoted environment data was refused"
      if ! "$real" workflow leaves "$tmp/quoted-mutation.yml" >"$tmp/quoted-leaves.jsonl"; then
        note "multiline quoted environment data could not be decoded"
      elif ! jq -se 'any(.[]; .path == ["jobs","placement-fixture","env","INPUT"] and .value == "two lines")' \
          "$tmp/quoted-leaves.jsonl" >/dev/null; then
        note "multiline quoted environment data is not at the intended environment path"
      fi
    elif [ "$quoted_fixture" = 13 ]; then
      placement_refused quoted-env-code "$tmp/quoted-mutation.yml" 'rule X' "$((base_lines + 7))"
    elif [ "$quoted_fixture" = 6 ]; then
      placement_refused quoted-flow-run "$tmp/quoted-mutation.yml" 'unsupported flow collection'
    else
      quote=double
      relative=4
      case $quoted_fixture in
        2 | 5) quote=single ;;
        3) relative=8 ;;
        7 | 9 | 10) relative=5 ;;
      esac
      placement_refused "quoted-$quoted_fixture" "$tmp/quoted-mutation.yml" \
        "parse: under-indented continuation line in $quote-quoted scalar at line $((base_lines + relative))"
    fi
    : >"$tmp/quoted-unsafe.yml"
  else
    printf '%s\n' "$line" >>"$tmp/quoted-unsafe.yml"
  fi
done <<'YAML'
jobs:
  check:
    steps:
      - run: "echo
        env:
          ${{ needs.decide.outputs.answers }}"
---
jobs:
  check:
    steps:
      - run: 'echo
        env:
          ${{ needs.decide.outputs.answers }}'
---
jobs:
  check:
    permissions:
      pull-requests: write
    steps:
      - uses: actions/github-script@f28e40c7f34bde8b3046d885e986cb6290c5673b
        with:
          script: "console.log(`
        env:
          ${{ needs.decide.outputs.answers }}`);"
---
jobs:
  check:
    steps:
      - run: "echo \"quoted\"
        env:
          ${{ needs.decide.outputs.answers }}"
---
jobs:
  check:
    steps:
      - run: 'echo ''quoted''
        env:
          ${{ needs.decide.outputs.answers }}'
---
jobs:
  check:
    steps:
      - {run: "echo
        env:
          ${{ needs.decide.outputs.answers }}"}
---
jobs:
  check:
    steps:
      - uses: actions/github-script@f28e40c7f34bde8b3046d885e986cb6290c5673b
        with: {script: "console.log(`
        env:
          ${{ needs.decide.outputs.answers }}`);"}
---
jobs:
  check:
    steps:
      - run: !!str "echo
        env:
          ${{ needs.decide.outputs.answers }}"
---
jobs:
  check:
    steps:
      - run:
          "echo
        env:
          ${{ needs.decide.outputs.answers }}"
---
jobs:
  check:
    steps:
      - ? run
        : "echo
        env:
          ${{ needs.decide.outputs.answers }}"
---
jobs:
  check:
    steps:
      - "r\u0075n": "echo
        env:
          ${{ needs.decide.outputs.answers }}"
---
env:
  INPUT: "two
    lines"
---
jobs:
  check:
    env:
      INPUT: "two
        lines"
    steps:
      - run: "${{ env.INPUT }}"
---
YAML
[ "$quoted_fixture" = 13 ] || note "expected 12 original quoted fixtures and one paired code-site refusal"
finish quoted-scalar-fixtures


start
while IFS='|' read -r name reason relative; do
  snippet=''
  while IFS= read -r line && [ "$line" != --- ]; do snippet+="$line"$'\n'; done
  cat "$wf" >"$tmp/placement-mutation.yml"
  printf '\n  placement-fixture:\n    steps:\n%s' "$snippet" >>"$tmp/placement-mutation.yml"
  placement_refused "$name" "$tmp/placement-mutation.yml" "$reason" "$((base_lines + relative))"
done <<'YAML'
shape-a|rule N|5
      # x: |
      - run: echo ${{ needs.d.outputs.p }}
---
shape-b|rule N|6
      - name: |
          step
        run: echo ${{ needs.d.outputs.p }}
---
shape-d|rule N|4
      - run: "${{ \x6eeeds.d.outputs.p }}"
---
shape-d2|expression count differs|4
      - run: "\x24{{ needs.d.outputs.p }}"
---
shape-e|rule X|6
      - env:
          X: ${{ needs.d.outputs.p }}
        run: echo ${{ env.X }}
---
alias|alias|4
      - run: *answers
---
to-json|rule N|4
      - name: ${{ toJSON(needs) }}
---
from-json|rule N|4
      - run: echo ${{ fromJSON(toJSON(needs)).decide.outputs.answers }}
---
computed-member|rule N|4
      - run: echo ${{ needs.decide[format('{0}puts','out')].answers }}
---
hash-content|rule N|4
      - run: echo a#${{ needs.d.outputs.p }}
---
script-indirection|rule X|7
      - env:
          X: ${{ needs.d.outputs.p }}
        with:
          script: ${{ env.X }}
---
multiline-plain-code|rule X|4
      - run: echo ${{ env.X }}
          [literal
      - run: echo , "unfinished
---
YAML
cat "$wf" >"$tmp/placement-mutation.yml"
printf '\n  placement-fixture:\n    steps:\n      - run: echo ok\rneeds.x\n' >>"$tmp/placement-mutation.yml"
placement_refused shape-c "$tmp/placement-mutation.yml" 'character U+000D outside LF and printable ASCII' "$((base_lines + 4))"
cat "$wf" >"$tmp/placement-mutation.yml"
printf '\n  placement-fixture:\n    env:\n      X: &answers ${{ needs.decide.outputs.answers }}\n    steps:\n      - run: *answers\n' >>"$tmp/placement-mutation.yml"
placement_refused env-anchor-alias "$tmp/placement-mutation.yml" 'anchor'
cat "$wf" >"$tmp/placement-mutation.yml"
printf '\n  placement-fixture:\n    steps:\n      - run: echo\n          [literal\n      - run: echo , "unfinished\n' >>"$tmp/placement-mutation.yml"
"$real" workflow placement "$tmp/placement-mutation.yml" || note "valid multiline plain shell data was refused"
finish decoded-placement-mutations

start
reads=$(grep -cE 'gh api' <<<"$joined")
timed=$(grep -cE 'timeout -k 5 120 gh api' <<<"$joined")
[ "$reads" -ge 2 ] && [ "$reads" = "$timed" ] || note "$timed of $reads gh api calls run under timeout -k 5 120"
grep -qE '^for tool in .*\btimeout\b' "$script" || note "land-decide.sh does not check for timeout"
finish every-read-has-a-timeout

echo "$pass passed, $fail failed"
[ "$fail" = 0 ]
