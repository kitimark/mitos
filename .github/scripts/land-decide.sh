#!/usr/bin/env bash
# Usage: .github/scripts/land-decide.sh <owner/name> <provenance-issue> <dir>
# Exit 0: decided, or skipped under the REST floor. Exit 1: refused, or the record or handoff could not be written. Exit 2: usage.
set -u

die() { printf 'land-decide: %s\n' "$1" >&2; exit 2; }
read_only=false
snapshot_args=()
case ${1:-} in
  --read-only) read_only=true; shift ;;
  --read-only-merge) read_only=true; snapshot_args=(--require-queue-git); shift ;;
esac
[ $# = 3 ] || die "usage: land-decide.sh <owner/name> <provenance-issue> <dir>"
repo=$1 issue=$2 out=$3
gate=${MITOS_GATE:-.lake/build/bin/mitos-gate}
fetch=${SNAPSHOT_FETCH:-gate/snapshot-fetch.sh}
floor=${LAND_REST_FLOOR:-300}
digester=${LAND_DIGEST_SCRIPT:-.github/scripts/land-digest.sh}
for tool in jq git date gh timeout sha256sum; do command -v "$tool" >/dev/null 2>&1 || die "$tool is not installed"; done
mkdir -p -- "$out" || die "cannot make the folder"
[ -z "$(ls -A -- "$out")" ] || die "the folder is not empty"

sha() { [[ $1 =~ ^[0-9a-f]{40}$ ]]; }
num() { [[ $1 =~ ^(0|[1-9][0-9]{0,18})$ ]]; }
trigger() {
  case ${LAND_EVENT:-workflow_dispatch} in
    push) jq -cn '{kind: "mainMoved"}' ;;
    workflow_run)
      sha "${LAND_EVENT_HEAD:-}" && [[ ${LAND_EVENT_CONCLUSION:-} =~ ^[a-z_]{1,32}$ ]] || return 1
      jq -cn --arg h "$LAND_EVENT_HEAD" --arg c "$LAND_EVENT_CONCLUSION" \
        '{kind: "gateDone", head: $h, conclusion: $c}' ;;
    issue_comment)
      num "${LAND_EVENT_PR:-}" && num "${LAND_EVENT_COMMENT:-}" || return 1
      jq -cn --argjson p "$LAND_EVENT_PR" --argjson c "$LAND_EVENT_COMMENT" \
        '{kind: "comment", pr: $p, id: $c}' ;;
    workflow_dispatch) jq -cn '{kind: "dispatch"}' ;;
    *) return 1 ;;
  esac
}
trig=$(trigger) || die "the trigger is not one this script records"
tool=$(git rev-parse --verify --quiet 'HEAD^{commit}') || die "not in a clone"
num "$floor" || die "LAND_REST_FLOOR is not a number"

unwritten() { printf 'land-decide: the record was not written\n' >&2; exit 1; }
now() { date -u +%s; }
lines() { if [ -f "$1" ]; then jq -Rsc 'split("\n") | map(select(. != ""))' "$1"; else echo '[]'; fi; }
t_job=${LAND_T0:-$(now)}; num "$t_job" || die "LAND_T0 is not a time"
t0=$(now)
stamp() { date -u -d "@$1" +%Y-%m-%dT%H:%M:%SZ; }
head_of() {
  jq -cn --argjson trigger "$trig" --arg read "$(stamp "$1")" --arg tool "$tool" \
    --argjson setup "$((t0 - t_job))" '{v: 1, trigger: $trigger, read: $read, tool: $tool, setup: $setup}'
}

left=$(timeout -k 5 120 gh api rate_limit --jq .resources.core.remaining 2>/dev/null </dev/null) || left=
if num "$left" && [ "$left" -lt "$floor" ]; then
  jq -c --argjson left "$left" 'del(.setup) + {outcome: {kind: "skipped", remaining: $left}}' \
    <<<"$(head_of "$t0")" >"$out/record.json" || unwritten
  printf 'land-decide: skipped, %s REST calls left\n' "$left"
  exit 0
fi

"$fetch" "$repo" "$issue" "$out/reads" 2>"$out/fetch.err"; code=$?
after=$(timeout -k 5 120 gh api "repos/$repo/branches/main" --jq .commit.sha \
  2>"$out/main-after.err" </dev/null); after_code=$?
if [ "$after_code" = 0 ] && sha "$after"; then
  after_said='[]'
else
  if [ "$after_code" = 0 ]; then why="gave no commit"; else why="exited $after_code"; fi
  printf 'land-decide: the second read of main %s\n' "$why" >>"$out/main-after.err"
  after='' after_said=$(lines "$out/main-after.err")
fi
t1=$(now)
stage=fetch
if [ "$code" = 0 ]; then
  stage=snapshot
  "$gate" snapshot "${snapshot_args[@]}" "$out/reads" >"$out/snapshot.json" 2>"$out/snapshot.err"; code=$?
fi
t2=$(now)
if [ "$code" = 0 ]; then
  stage=land
  "$gate" land "$out/snapshot.json" >"$out/decision.json" 2>"$out/land.err"; code=$?
fi
t3=$(now)

main=$(jq -er '.commit.sha' "$out/reads/main.json" 2>/dev/null) && sha "$main" || main=
reads=$(find "$out/reads" -name '*.json' 2>/dev/null | wc -l)
head=$(jq -c --arg main "$main" --arg after "$after" --argjson afterSaid "$after_said" \
  --argjson reads "$reads" --argjson unread "$(lines "$out/fetch.err")" \
  --argjson fetch "$((t1 - t0))" --argjson snapshot "$((t2 - t1))" --argjson decide "$((t3 - t2))" \
  '{v, trigger, read, main: $main, mainAfter: $after, mainAfterSaid: $afterSaid, tool,
    cost: {setup, fetch: $fetch, snapshot: $snapshot, decide: $decide, reads: $reads},
    unread: $unread}' <<<"$(head_of "$t1")")

if [ "$code" = 0 ] && [ "$main" != "$after" ] &&
    jq -e '.ordinary != null' "$out/decision.json" >/dev/null 2>&1; then
  code=1 stage=land
  printf '%s\n' 'land-decide: ordinary base changed or could not be confirmed' >>"$out/land.err"
fi
if [ "$code" != 0 ] || [ -z "$main" ]; then
  jq -c --arg stage "$stage" --argjson said "$(lines "$out/$stage.err")" \
    '. + {outcome: {kind: "refused", stage: $stage, said: $said}}' <<<"$head" >"$out/record.json" || unwritten
  printf 'land-decide: refused at %s\n' "$stage" >&2
  exit 1
fi

trees='[]'
while read -r commit; do
  sha "$commit" || continue
  tree=$(git rev-parse --verify --quiet "$commit^{tree}") || continue
  trees=$(jq -c --arg c "$commit" --arg t "$tree" '. + [{commit: $c, tree: $t}]' <<<"$trees")
done < <(jq -r '.prs[] | select(.base.kind == "clean") | .base.replay' "$out/snapshot.json")

jq -c --argjson head "$head" --argjson trees "$trees" --slurpfile decision "$out/decision.json" \
  --argjson notes "$(lines "$out/snapshot.err")" \
  '$head + {outcome: {kind: "decided", snapshot: ., decision: $decision[0], trees: $trees,
    notes: $notes}}' "$out/snapshot.json" >"$out/record.json" || unwritten
cat "$out/decision.json" "$out/snapshot.err"
if [ "$read_only" = true ]; then exit 0; fi

closes_of() {
  local d=$out/closes n got decided
  mkdir -p -- "$d/issues" || return 1
  jq -ce --argjson n "$1" '[.[][] | select(.number == $n)] | if length == 1 then .[0] else error("") end' \
    "$out/reads/open.json" >"$d/pull.json" 2>/dev/null || return 1
  "$gate" land-closes "$repo" "$d/pull.json" >"$d/named.json" 2>>"$d/err" || return 1
  while IFS= read -r n; do
    [[ $n =~ ^[1-9][0-9]{0,6}$ ]] || return 1
    if got=$(timeout -k 5 120 gh api "repos/$repo/issues/$n" 2>>"$d/err" </dev/null); then
      printf '%s\n' "$got" >"$d/issues/issue-$n.json" || return 1
    else
      jq -e '.status == "404" or .status == "410"' <<<"$got" >/dev/null 2>&1 || return 1
    fi
  done < <(jq -r '.named[]' "$d/named.json")
  decided=$("$gate" land-closes "$repo" "$d/pull.json" "$d/issues" 2>>"$d/err") || return 1
  jq -ce '.closes | arrays | select(length <= 10)' <<<"$decided"
}

bundle() {
  git merge-base --is-ancestor "$2" "$1" >/dev/null 2>&1 && git update-ref refs/land/replay "$1" \
    && git bundle create -q "$out/replay.bundle" refs/land/replay "^$2" >/dev/null 2>&1 \
    && [ "$(git bundle list-heads "$out/replay.bundle" 2>/dev/null)" = "$1 refs/land/replay" ]
}

written_plan() {
  local plan pr
  plan=$(jq -ce 'def sha: type == "string" and test("^[0-9a-f]{40}$");
    def id: type == "number" and . >= 1 and floor == .;
    .plan | select(type == "object" and (.pr == null or (.pr | id))
      and ((.kind == "idle" and keys == ["kind"])
        or (.kind == "push" and keys == ["expect", "kind", "onto", "pr", "replay"]
          and (.expect | sha) and (.replay | sha) and (.onto | sha))
        or (.kind == "merge" and keys == ["head", "kind", "onto", "pr"] and (.head | sha)
          and (.onto | sha))
        or (.kind == "rerun" and keys == ["head", "kind", "pr"] and (.head | sha))))' \
    "$out/decision.json" 2>/dev/null) || return 1
  pr=$(jq -r '.pr // ""' <<<"$plan")
  case $(jq -r .kind <<<"$plan") in
    idle) return 0 ;;
    push) bundle "$(jq -r .replay <<<"$plan")" "$(jq -r .onto <<<"$plan")" || return 1 ;;
    rerun)
      plan=$(jq -ce --argjson p "$plan" 'def id: type == "number" and . >= 1 and floor == .;
        select(.status == "completed" and .conclusion == "cancelled" and .head_sha == $p.head
          and (.id | id) and (.run_attempt | id)) | $p + {run: .id, attempt: .run_attempt}' \
        "$out/reads/gate-run-$pr.json" 2>/dev/null) || return 1 ;;
  esac
  if jq -e --argjson p "$pr" '(.protectedByLabel // []) | index($p) != null' "$out/snapshot.json" >/dev/null; then
    plan=$(jq -ce '. + {requiresLabel:true}' <<<"$plan") || return 1
  fi
  printf '%s\n' "$plan"
}

handoff() {
  local merge pr='' head='' approval='' digest='' requires_spec='' answers closes='' plan
  "$gate" land-answers "$out/snapshot.json" >"$out/answers.json" 2>"$out/answers.err" || return 1
  jq -e 'type == "object" and has("merge") and has("answers")' "$out/answers.json" >/dev/null || return 1
  answers=$(jq -ce '.answers | arrays | select(length <= 100)' "$out/answers.json") && [ "${#answers}" -le 65536 ] || return 1
  merge=$(jq -c '.merge' "$out/answers.json") || return 1
  jq -e --argjson m "$merge" --slurpfile snapshot "$out/snapshot.json" '
    .next as $front
    | [($snapshot[0].ordinary // [])[] | select(.pr == $front)] == [.ordinary | values]
      and (.plan.kind == "idle" or .plan.pr == $front)
      and (if .plan.kind == "merge" then $m != null and $m.pr == .plan.pr and $m.head == .plan.head
           else $m == null end)' "$out/decision.json" >/dev/null || return 1
  if jq -e '.ordinary != null' "$out/decision.json" >/dev/null; then
    [ -z "${GITHUB_OUTPUT:-}" ] || printf 'answers=%s\nplan=\n' "$answers" >>"$GITHUB_OUTPUT" || return 1
    return 0
  fi
  if [ "$merge" != null ]; then
    pr=$(jq -r .pr <<<"$merge") head=$(jq -r .head <<<"$merge") approval=$(jq -r .approval <<<"$merge")
    [[ $pr =~ ^[1-9][0-9]{0,6}$ && $head =~ ^[0-9a-f]{40}$ && $approval =~ ^[1-9][0-9]{0,19}$ ]] || return 1
    requires_spec=$(jq -r .requiresSpec <<<"$merge")
    [[ $requires_spec = true || $requires_spec = false ]] || return 1
    digest=$("$digester" "$out/reads/comments-$pr.json" "$out/reads/review-comments-$pr.json" \
      "$out/reads/reviews-$pr.json") || return 1
    closes=$(closes_of "$pr") || {
      closes=null
      cat -- "$out/closes/err" >&2 2>/dev/null
      printf 'land-decide: the issues #%s closes were not read\n' "$pr" >&2
    }
  fi
  plan=$(written_plan) || return 1
  [ -z "${GITHUB_OUTPUT:-}" ] || printf 'pr=%s\nhead=%s\napproval=%s\ndigest=%s\nrequires_spec=%s\nanswers=%s\ncloses=%s\nplan=%s\n' \
    "$pr" "$head" "$approval" "$digest" "$requires_spec" "$answers" "$closes" "$plan" >>"$GITHUB_OUTPUT"
}
handoff || { cat "$out/answers.err" >&2; printf 'land-decide: the handoff was not written\n' >&2; exit 1; }
