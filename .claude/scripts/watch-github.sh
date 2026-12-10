#!/usr/bin/env bash
set -u

say() { printf 'watch-github: %s\n' "$1"; }
die() { say "$1"; exit 1; }

dir=${1:-}
[ -n "$dir" ] || die "usage: watch-github.sh <state-dir>"
owner=${WATCH_OWNER:-kitimark}
interval=${WATCH_INTERVAL:-60}
polls=${WATCH_POLLS:-0}
maxlines=${WATCH_MAX_LINES:-30}
checks=${WATCH_CHECKS:-gate,prove,scorecard-comment}
since_seed=${WATCH_SINCE:-}
ci_minutes=${WATCH_CI_MINUTES:-10}
fixed_now=${WATCH_NOW:-}
comment_window_s=300
own_ttl_s=300
tier_owner=0
tier_state=1
tier_other=2
thread_cap=60
[[ $owner =~ ^[A-Za-z0-9]([A-Za-z0-9-]{0,38})$ ]] || die "WATCH_OWNER is not a GitHub login"
[[ $interval =~ ^[0-9]+$ && $polls =~ ^[0-9]+$ ]] || die "WATCH_INTERVAL and WATCH_POLLS must be whole numbers"
[[ $maxlines =~ ^[1-9][0-9]{0,3}$ ]] || die "WATCH_MAX_LINES must be a whole number from 1 to 9999"
[[ $checks =~ ^[A-Za-z0-9._-]+(,[A-Za-z0-9._-]+)*$ ]] || die "WATCH_CHECKS must be check names separated by commas"
[[ $ci_minutes =~ ^[1-9][0-9]{0,3}$ ]] || die "WATCH_CI_MINUTES must be a whole number from 1 to 9999"
[ -z "$fixed_now" ] || [[ $fixed_now =~ ^[0-9]{1,12}$ ]] || die "WATCH_NOW must be epoch seconds"
[ -z "$since_seed" ] || [[ $since_seed =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ ]] \
  || die "WATCH_SINCE must be a UTC time such as 2026-11-09T09:45:00Z"
for tool in gh jq git flock timeout; do
  command -v "$tool" >/dev/null 2>&1 || die "$tool is not installed"
done
now_s() { if [ -n "$fixed_now" ]; then echo "$fixed_now"; else date -u +%s; fi; }

script_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
# shellcheck source-path=SCRIPTDIR source=lib/origin-repo.sh
source "$script_dir/lib/origin-repo.sh"
origin_repo

mkdir -p "$dir" 2>/dev/null || die "cannot make the state directory"
touch "$dir/lock" 2>/dev/null || die "cannot write the state directory"
exec 9>"$dir/lock"
flock -n 9 || die "another watcher uses this state directory"
touch "$dir/seen" "$dir/heads-seen" "$dir/own-comments" || die "cannot write the state directory"
if [ ! -s "$dir/start" ]; then
  if [ -n "$since_seed" ]; then
    seed_s=$(date -u -d "$since_seed" +%s 2>/dev/null) || die "WATCH_SINCE is not a valid time"
    printf '%s\n' "$since_seed" >"$dir/start"
    printf '%s\n' "$((seed_s + comment_window_s))" >"$dir/cursor"
    touch "$dir/seeded"
  else
    date -u -d "@$(now_s)" +%Y-%m-%dT%H:%M:%SZ >"$dir/start"
  fi
fi
start=$(cat "$dir/start")
[[ $start =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ ]] || die "the start file in the state directory is not a UTC time"
[ -s "$dir/cursor" ] || now_s >"$dir/cursor"
# The cursor goes into shell arithmetic, which would run a command substitution in it.
cursor=$(cat "$dir/cursor")
[[ $cursor =~ ^[0-9]{1,12}$ ]] || die "the cursor file in the state directory is not a whole number"

# shellcheck disable=SC2016 # jq variables, not shell ones
defs='
def invisible_format_chars: "[\\p{Cf}\u034f\u115f\u1160\u17b4\u17b5\u180b-\u180f\u3164\ufe00-\ufe0f\uffa0\\x{E0000}-\\x{E007F}\\x{E0100}-\\x{E01EF}]";
def control_line_space_chars: "[\\p{Cc}\\p{Zl}\\p{Zp}\\p{Zs}]+";
def clean($n): tostring
  | gsub(invisible_format_chars; "")
  | gsub(control_line_space_chars; " ")
  | sub("^ "; "") | sub(" $"; "") | .[0:$n];
def lst: if length == 0 then "-" else .[0:20] | join(",") end;
def num: tostring | select(test("^[0-9]+$"));
def ours: .user.login == $owner;
def who: if ours then "" else " outside" end;
def ts: select(type == "string" and test("^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$"));
def newest_run:
  if (.[0].name == "scorecard-comment") and any(.[]; .conclusion != "skipped")
  then map(select(.conclusion != "skipped")) | max_by(.id)
  else max_by(.id)
  end;
'
comment_defs='include "comment-voice";'

w="$dir/poll"
drop_lock_fd() { "$@" 9>&-; }
api() {
  drop_lock_fd timeout -k 2 20 gh api "${@:2}" >"$w/$1" 2>/dev/null </dev/null
}

is_first_poll() { [ ! -e "$dir/snapshot" ]; }

fetch_runs_before_heads() {
  api runs.json "repos/$repo/actions/workflows/ci.yml/runs?per_page=100" || return 1
  api open.json --paginate "repos/$repo/pulls?state=open&per_page=100" || return 1
  api closed.json "repos/$repo/pulls?state=closed&sort=updated&direction=desc&per_page=50" || return 1
  api main.json "repos/$repo/branches/main" || return 1
}

threads_to_scan() {
  if is_first_poll; then
    api issues.json --paginate --slurp "repos/$repo/issues?state=open&sort=updated&direction=desc&per_page=100" || return 1
    jq -r --rawfile out "$w/outside" --argjson cap "$thread_cap" '($out | split("\n") | map(select(. != ""))) as $o
      | [.[][] | select((.comments // 0) > 0 or .pull_request != null) | .number | tostring
         | select(test("^[0-9]+$")) | select(IN($o[]) | not)] | .[0:$cap] | .[]' \
      "$w/issues.json" >"$w/threads.raw" 2>/dev/null || return 1
  else
    jq -n -r -L "$script_dir/lib" --arg owner "$owner" "$comment_defs$defs"'
      [(input | .[][] | select(issue_voice($owner).kind == "owner") | .issue_url),
       (input | .[][] | select(legacy_voice($owner).kind == "owner") | .pull_request_url)]
      | map((. // "") | split("/") | last | num) | unique | .[]' \
      "$w/icomments.json" "$w/rcomments.json" >"$w/threads.raw" 2>/dev/null || return 1
  fi
}

confirm_missing_runs() {
  : >"$w/always.ok"
  if [ -e "$dir/ci-ok" ]; then cp "$dir/ci-ok" "$w/ci-ok" || return 1; else : >"$w/ci-ok"; fi
  local key rest pr hsha
  while IFS=$'\t' read -r key rest; do
    case $key in
      "ci-norun "*)
        read -r _ pr hsha <<<"$key"
        grep -qxF "$key" "$dir/seen" && continue
        grep -qxF "$pr $hsha" "$w/ci-ok" && continue
        api "confirm-$pr.json" "repos/$repo/actions/workflows/ci.yml/runs?head_sha=$hsha&per_page=5" || return 1
        if jq -e --arg s "$hsha" '[.workflow_runs[] | select(.head_sha == $s)] | length > 0' \
          "$w/confirm-$pr.json" >/dev/null 2>&1; then
          echo "$pr $hsha" >>"$w/ci-ok"
          continue
        fi ;;
    esac
    printf '%s\t%s\n' "$key" "$rest" >>"$w/always.ok"
  done <"$w/always"
  mv "$w/always.ok" "$w/always" || return 1
}

poll() {
  rm -rf "$w" && mkdir "$w" || return 1
  local since now
  since=$(date -u -d "@$((cursor - comment_window_s))" +%Y-%m-%dT%H:%M:%SZ) || return 1
  now=$(now_s)
  printf '%s\n' "$now" >"$w/now"
  fetch_runs_before_heads || return 1
  api icomments.json --paginate --slurp "repos/$repo/issues/comments?since=$since&per_page=100" || return 1
  api rcomments.json --paginate --slurp "repos/$repo/pulls/comments?since=$since&per_page=100" || return 1
  jq -r --arg owner "$owner" --argjson tier_owner "$tier_owner" --argjson tier_state "$tier_state" --argjson tier_other "$tier_other" "$defs"'
    .[] | select((.number | type) == "number" and (.head.sha // "" | test("^[0-9a-f]{40}$")) and ours)
    | "\(.number) \(.head.sha)"' "$w/open.json" >"$w/heads" 2>/dev/null || return 1
  jq -r --arg owner "$owner" --argjson tier_owner "$tier_owner" --argjson tier_state "$tier_state" --argjson tier_other "$tier_other" "$defs"'.[] | select(ours | not) | .number | num' "$w/open.json" >"$w/outside" 2>/dev/null || return 1
  local n sha
  while read -r n sha; do
    api "checks-$n.json" "repos/$repo/commits/$sha/check-runs?per_page=100" || return 1
    api "reviews-$n.json" --paginate --slurp "repos/$repo/pulls/$n/reviews?per_page=100" || return 1
  done <"$w/heads"

  threads_to_scan || return 1
  grep -vxF -f "$w/outside" "$w/threads.raw" >"$w/threads" || :
  echo '[[]]' >"$w/none.json"
  : >"$w/scan"
  local t rc rv
  while read -r t; do
    api "tic-$t.json" --paginate --slurp "repos/$repo/issues/$t/comments?per_page=100" || return 1
    rc=$w/none.json rv=$w/none.json
    if grep -q "^$t " "$w/heads"; then
      api "trc-$t.json" --paginate --slurp "repos/$repo/pulls/$t/comments?per_page=100" || return 1
      rc=$w/trc-$t.json rv=$w/reviews-$t.json
    fi
    printf '%s %s %s\n' "$t" "$rc" "$rv" >>"$w/scan"
  done <"$w/threads"

  : >"$w/heads-seen"
  while read -r n sha; do
    awk -v n="$n" -v s="$sha" -v now="$now" '$1 == n && $2 == s { t = $3 } END { print n, s, (t ? t : now) }' \
      "$dir/heads-seen" >>"$w/heads-seen"
  done <"$w/heads"

  {
    jq -r --arg owner "$owner" --argjson tier_owner "$tier_owner" --argjson tier_state "$tier_state" --argjson tier_other "$tier_other" "$defs"'
      .[] | "pr #\(.number | num)\(who) labels=\([.labels[].name | clean(50)] | sort | lst) assignees=\([.assignees[].login | clean(40)] | sort | lst)"' \
      "$w/open.json" &&
    jq -r '"main \(.commit.sha | select(test("^[0-9a-f]{40}$")) | .[0:7])"' "$w/main.json" &&
    while read -r n sha; do
      jq -r --arg owner "$owner" --arg n "$n" --arg h "${sha:0:7}" --arg checks "$checks" --argjson tier_owner "$tier_owner" --argjson tier_state "$tier_state" --argjson tier_other "$tier_other" "$defs"'
        ($checks | split(",")) as $listed
        | [.check_runs | group_by(.name)[] | newest_run] as $runs
        | ([$runs[] | select(.name | IN($listed[])) | "\(.name)=\(.conclusion // "pending" | clean(20))"]
           | sort | lst) as $shown
        | ([$runs[] | select(.name | IN($listed[]) | not)] | length) as $other
        | "pr #\($n) head \($h) checks \($shown)\(if $other > 0 then " unlisted=\($other)" else "" end)"' \
        "$w/checks-$n.json" || return 1
    done <"$w/heads"
  } >"$w/snapshot.raw" 2>/dev/null || return 1
  LC_ALL=C sort "$w/snapshot.raw" >"$w/snapshot" || return 1

  {
    while read -r t rc rv; do
      jq -n -r -L "$script_dir/lib" --rawfile own "$dir/own-comments" \
        --arg owner "$owner" --arg t "$t" --argjson tier_owner "$tier_owner" "$comment_defs$defs"'
        ($own | split("\n")) as $recorded
        | [ (input | .[][] | issue_voice($owner) as $voice | (.id | num) as $id
           | (any($recorded[]; . == $id)) as $self
           | {k: "comment", what: "owner comment", id: $id, t: (.created_at | ts),
              words: ($voice.kind == "owner" and ($self | not)), answer: ($self or $voice.answer), body}),
          (input | .[][] | legacy_voice($owner) as $voice
           | {k: "review-comment", what: "owner review comment", id: (.id | num), t: (.created_at | ts),
              words: ($voice.kind == "owner"), answer: $voice.answer, body}),
          (input | .[][] | select(.state == "APPROVED" or .state == "CHANGES_REQUESTED" or (.body // "") != "")
           | legacy_voice($owner) as $voice
           | {k: "review", what: "owner review", id: (.id | num), t: (.submitted_at | ts),
              words: ($voice.kind == "owner"), answer: $voice.answer, body,
              state: (.state | ascii_downcase | clean(20))}) ]
        | (map(select(.answer) | .t) | max) as $last
        | .[] | select(.words and ($last == null or .t > $last))
        | "\(.k) \(.id)\t\($tier_owner)\t\(.what) \(.id) on #\($t): \(if .k == "review" then "\(.state): " else "" end)\(.body // "" | clean(120))"' \
        "$w/tic-$t.json" "$rc" "$rv" || return 1
    done <"$w/scan"
    jq -n -r --arg owner "$owner" --argjson now "$now" --argjson lim "$((ci_minutes * 60))" \
      --rawfile seen "$w/heads-seen" --slurpfile open "$w/open.json" --slurpfile main "$w/main.json" --argjson tier_owner "$tier_owner" --argjson tier_state "$tier_state" --argjson tier_other "$tier_other" "$defs"'
      def mins: (. / 60 | floor | tostring) + " min";
      ($main[0].commit.sha) as $msha
      | ([$open[][] | .head.sha] + [$msha]) as $heads
      | ($open | [.[][] | {key: .head.sha, value: "pr #\(.number | num)\(who)"}] | from_entries) as $pr
      | [input.workflow_runs[]
         | select((.id | type) == "number" and (.head_sha | type) == "string" and (.status | type) == "string")
         | {id, sha: .head_sha, status, created: (.created_at | ts | fromdateiso8601)}] as $runs
      | ($seen | split("\n") | map(select(. != "") | split(" ")
         | {n: .[0], sha: .[1], t: (.[2] | tonumber)})[]
         | select($now - .t >= $lim) as $h
         | select([$runs[] | select(.sha == $h.sha)] == [])
         | "ci-norun \(.n) \(.sha)\t\($tier_state)\tci: pr #\(.n) head \(.sha[0:7]) has no ci run \(($now - .t) | mins) after its push"),
        ($runs[] | select(.status | IN("queued", "waiting", "pending", "requested"))
         | select($now - .created >= $lim)
         | "ci-queued \(.id)\t\($tier_state)\tci: run \(.id) queued for \(($now - .created) | mins) on \($pr[.sha] // (if .sha == $msha then "main" else "an old head" end)) head \(.sha[0:7])"),
        ($runs[] | select(.status != "completed" and (.sha | IN($heads[]) | not))
         | "ci-stale \(.id)\t\($tier_state)\tci: run \(.id) is \(.status | clean(20)) on \(.sha[0:7]), which is no longer the head of any open PR or main")' \
      "$w/runs.json"
  } >"$w/always" 2>/dev/null || return 1
  confirm_missing_runs || return 1
  {
    jq -r --arg start "$start" --arg owner "$owner" --argjson tier_owner "$tier_owner" --argjson tier_state "$tier_state" --argjson tier_other "$tier_other" "$defs"'
      .[] | select(.closed_at != null and .closed_at >= $start)
      | "closed \(.number | num) \(.closed_at | clean(20))\t\(if ours then $tier_state else $tier_other end)\tpr #\(.number | num)\(who) \(if .merged_at != null then "merged" else "closed" end) at \(.closed_at | clean(20) | .[0:16])Z"' \
      "$w/closed.json" &&
    jq -r -L "$script_dir/lib" --arg owner "$owner" --argjson tier_owner "$tier_owner" --argjson tier_other "$tier_other" "$comment_defs$defs"'
      .[][] | issue_voice($owner) as $voice
      | (.id | num) as $id
      | (.issue_url // "" | split("/") | last // "" | num) as $thread
      | (if $voice.slug then " (\($voice.slug))" else "" end) as $app
      | (if $voice.kind == "owner" then $tier_owner else $tier_other end) as $tier
      | "comment \($id)\t\($tier)\t\($voice.kind) comment \($id)\($app) on #\($thread): \(.body // "" | clean(120))"' \
      "$w/icomments.json" &&
    jq -r -L "$script_dir/lib" --arg owner "$owner" --argjson tier_owner "$tier_owner" "$comment_defs$defs"'
      .[][] | select(legacy_voice($owner).kind == "owner")
      | "review-comment \(.id | num)\t\($tier_owner)\towner review comment \(.id | num) on #\(.pull_request_url // "" | split("/") | last // "" | num): \(.body // "" | clean(120))"' \
      "$w/rcomments.json" &&
    while read -r n sha; do
      jq -r -L "$script_dir/lib" --arg owner "$owner" --arg n "$n" --argjson tier_owner "$tier_owner" "$comment_defs$defs"'
        .[][] | select(legacy_voice($owner).kind == "owner")
        | select(.state == "APPROVED" or .state == "CHANGES_REQUESTED" or (.body // "") != "")
        | "review \(.id | num)\t\($tier_owner)\towner review \(.id | num) on #\($n): \(.state | ascii_downcase | clean(20)): \(.body // "" | clean(120))"' \
        "$w/reviews-$n.json" || return 1
    done <"$w/heads"
  } >"$w/events" 2>/dev/null || return 1
}

own_filter() {
  local from=-1 to prev=$dir/snapshot
  [ -s "$dir/own-from" ] && from=$(cat "$dir/own-from")
  [[ $from =~ ^[0-9]{1,12}$ ]] || from=-1
  to=$(cat "$w/now")
  [ -e "$prev" ] || prev=/dev/null
  (
    flock -w 2 8 || exit 1
    awk -v from="$from" -v to="$to" -v upto="$(now_s)" -v ttl="$own_ttl_s" -v keep="$w/own-writes.keep" '
      function setof(s, arr,   m, i) {
        split("", arr)
        if (s == "-") return 0
        m = split(s, parts, ",")
        if (m >= 20) return -1
        for (i = 1; i <= m; i++) {
          if (parts[i] == "" || (parts[i] in arr)) return -1
          arr[parts[i]] = 1
        }
        return m
      }
      function same(a, b,   k) {
        for (k in a) if (!(k in b)) return 0
        for (k in b) if (!(k in a)) return 0
        return 1
      }
      function made(n, newl, newa,   l, a, nl, na, i, kv) {
        if (setof(prevl[n], l) < 0 || setof(preva[n], a) < 0) return 0
        if (setof(newl, nl) < 0 || setof(newa, na) < 0) return 0
        for (i = 1; i <= nops[n]; i++) {
          split(op[n, i], kv, " ")
          if (kv[1] == "assign") a[kv[2]] = 1
          else if (kv[1] == "unassign") delete a[kv[2]]
          else if (kv[1] == "label") l[kv[2]] = 1
          else if (kv[1] == "unlabel") delete l[kv[2]]
        }
        return same(l, nl) && same(a, na)
      }
      BEGIN { printf "" >keep }
      FILENAME == ARGV[1] {
        if (NF < 3 || NF > 4 || $1 !~ /^[0-9]+$/ || $3 !~ /^[0-9]+$/) next
        r = $1 + 0
        if (r >= to && r <= upto) { print >keep; next }
        if (from < 0 || r < from || r >= to || r < to - ttl) next
        if (NF == 3 && ($2 == "merge" || $2 == "close")) ev[$2 " " $3] = 1
        else if (NF == 4 && $2 ~ /^(assign|unassign|label|unlabel)$/) op[$3, ++nops[$3]] = $2 " " $4
        next
      }
      FILENAME == ARGV[2] {
        if ($0 ~ /^pr #[0-9]+ labels=[^ ]+ assignees=[^ ]+$/) {
          n = substr($2, 2); prevl[n] = substr($3, 8); preva[n] = substr($4, 11)
        }
        next
      }
      {
        text = substr($0, index($0, "\t") + 1)
        n = substr(text, 5); sub(/ .*/, "", n)
        if (text ~ /^pr #[0-9]+ merged at / && (("merge " n) in ev)) next
        if (text ~ /^pr #[0-9]+ closed at / && (("close " n) in ev)) next
        if (text ~ /^pr #[0-9]+ labels=[^ ]+ assignees=[^ ]+$/ && (n in nops) && (n in prevl)) {
          split(text, f, " ")
          if (made(n, substr(f[3], 8), substr(f[4], 11))) next
        }
        print
      }' "$dir/own-writes" "$prev" "$w/lines" && mv "$w/own-writes.keep" "$dir/own-writes"
  ) 8>"$dir/own.lock"
}

drop_own_echoes() {
  if [ -s "$dir/own-writes" ] && own_filter >"$w/kept" 2>/dev/null; then
    cat "$w/kept"
  else
    cat "$w/lines"
  fi
}

report() {
  : >"$w/newkeys"
  local quiet=0
  if is_first_poll && [ ! -e "$dir/seeded" ]; then quiet=1; fi
  awk -F '\t' -v keys="$w/newkeys" -v quiet="$quiet" -v always="$w/always" '
    FILENAME == ARGV[1] { seen["comment " $0] = 1; next }
    FILENAME == ARGV[2] { seen[$0] = 1; next }
    !($1 in seen) { seen[$1] = 1; print $1 >keys; if (!quiet || FILENAME == always) print $2 "\t" $3 }' \
    "$dir/own-comments" "$dir/seen" "$w/always" "$w/events" >"$w/new-events"
  {
    cat "$w/new-events"
    if ! is_first_poll; then
      LC_ALL=C comm -13 "$dir/snapshot" "$w/snapshot" | awk -v tier_state="$tier_state" -v tier_other="$tier_other" \
        '{ print (/^pr #[0-9]+ outside / ? tier_other : tier_state) "\t" $0 }'
    fi
  } >"$w/lines"
  drop_own_echoes | LC_ALL=C sort -s -t "$(printf '\t')" -k1,1 | cut -f2- >"$w/out"
  local total
  total=$(wc -l <"$w/out")
  head -n "$maxlines" "$w/out"
  if [ "$total" -gt "$maxlines" ]; then
    say "$((total - maxlines)) more changes in this poll are not shown; read them over REST"
  fi
  cat "$w/newkeys" >>"$dir/seen"
  if [ "$(wc -l <"$dir/seen")" -gt 5000 ]; then
    tail -n 5000 "$dir/seen" >"$w/seen" && mv "$w/seen" "$dir/seen"
  fi
  mv "$w/snapshot" "$dir/snapshot"
  mv "$w/heads-seen" "$dir/heads-seen"
  tail -n 500 "$w/ci-ok" >"$dir/ci-ok"
  rm -f "$dir/seeded"
  cursor=$(cat "$w/now")
  printf '%s\n' "$cursor" >"$dir/cursor"
  printf '%s\n' "$cursor" >"$dir/own-from"
}

fails=0
count=0
while :; do
  if poll; then
    fails=0
    if [ -e "$dir/unreachable" ]; then
      rm -f "$dir/unreachable"
      say "GitHub answers again"
    fi
    report
  else
    fails=$((fails + 1))
    if [ "$fails" = 5 ]; then
      touch "$dir/unreachable"
      say "GitHub unreachable or answering oddly for 5 polls in a row; still trying"
    fi
  fi
  count=$((count + 1))
  [ "$polls" -gt 0 ] && [ "$count" -ge "$polls" ] && break
  drop_lock_fd sleep "$interval"
done
