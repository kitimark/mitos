#!/usr/bin/env bash
# unit-ledger.sh, unit-shadow.sh and units-report.sh on a scratch repository, with a stub of gh, lake and the gate. It
# checks which runs count, and which ledger a pull request's run skips by.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/bin" "$work/api"

cat > "$work/bin/gh" <<'STUB'
#!/usr/bin/env bash
set -euo pipefail
route=$2
if [ "$route" = -X ]; then route=$4; fi
route=${route#repos/owner/repo/} route=${route%%\?*}
file=$STUB_API/${route//\//_}
[ -f "$file" ] || { echo "no route $route" >&2; exit 1; }
if [ "${3:-}" = --jq ]; then jq -r "$4" "$file"; else cat "$file"; fi
STUB
cat > "$work/bin/gate" <<'STUB'
#!/usr/bin/env bash
set -euo pipefail
if [ "$1 $2" = "units shadow" ]; then
  id=$(head -n 1 "$5" | cut -f1,3 | tr '\t' ' ')
  if [ "${id%% *}" = "${STUB_SLOW:-}" ]; then sleep 30; fi
  [ "$(cat "$3")" = receipts ] && [ "${id%% *}" != "${STUB_BAD:-}" ] || exit 1
  echo "compared $id $(git -C "$6" rev-parse HEAD)$([ "$7" = - ] || echo " by $(cat "$7")")"
  printf '%s\tx\t2\t1\t%s\n' "${id%% *}" "${STUB_SUSPECT:--}" > "$4"
  exit 0
fi
if [ "$1 $2" = "units report" ]; then echo "report $3 $4"; exit 0; fi
if [ "$1 $2" = "units skip" ]; then
  [ -z "${STUB_SKIP_FAILS:-}" ] || exit 1
  echo "asked $(cat "$3") $(git -C "$5" rev-parse HEAD) $(git -C "$6" rev-parse HEAD)" >> "$STUB_ASKED"
  printf '%s' "$STUB_SKIP"
  exit 0
fi
[ "$1 $2" = "units ledger" ] || exit 9
old=$4 new=$5 missing=$6
shift 6
if [ -f "$old" ]; then echo "old $(cat "$old")"; else echo "old none"; fi
while [ $# -gt 0 ]; do
  echo "source $(head -n 1 "$1" | cut -f1,3 | tr '\t' ' ') $(git -C "$2" rev-parse HEAD)$([ "$3" = - ] || echo " by $(cat "$3")")"
  shift 3
done
echo ledger > "$new"
printf '%s' "$STUB_MISSING" > "$missing"
STUB
cat > "$work/bin/lake" <<'STUB'
#!/bin/sh
exit "${STUB_LAKE:-0}"
STUB
chmod +x "$work/bin/gh" "$work/bin/gate" "$work/bin/lake"

# main is P, N, M. Pull request 5 has the head H and made M. CI tested the commit T, which has the files of M.
# D is a commit with other files that main does not hold.
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@example.com GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@example.com
git init -q -b main "$work/origin"
cd "$work/origin"
mkdir -p .github/scripts && cp "$root"/.github/scripts/unit{-ledger,-runs,-shadow,s-report}.sh .github/scripts/
commit() { echo "$1" > f && git add . && git commit -qm "$1" && git rev-parse HEAD; }
P=$(commit p) && git switch -qc d && D=$(commit d) && git switch -q main && N=$(commit n) && M=$(commit m)
H=1111111111111111111111111111111111111111 T=2222222222222222222222222222222222222222
G=3333333333333333333333333333333333333333 U=4444444444444444444444444444444444444444

run_json() { # id workflow branch event head conclusion [ended] [repo]
  jq -nc --argjson id "$1" --arg p ".github/workflows/$2" --arg b "$3" --arg e "$4" --arg h "$5" --arg c "$6" \
    --arg u "${7:-2026-12-25T02:00:00Z}" --arg r "${8:-owner/repo}" \
    '{id: $id, path: $p, head_branch: $b, event: $e, head_sha: $h, conclusion: $c, status: "completed", run_attempt: 1,
      created_at: "2026-12-25T01:00:00Z", updated_at: $u, head_repository: {full_name: $r}}'
}
runs() { # workflow run...
  local f=$1 r; shift
  printf '%s\n' "$@" | jq -sc '{workflow_runs: .}' > "$work/api/actions_workflows_${f}_runs"
  for r in "$@"; do echo "$r" > "$work/api/actions_runs_$(jq .id <<< "$r")"; done
}
pull() { # number head commit-of-main [repo]
  jq -nc --argjson n "$1" --arg h "$2" --arg m "$3" --arg r "${4:-owner/repo}" \
    '[{number: $n, merge_commit_sha: $m, head: {sha: $h, repo: {full_name: $r}}}]' > "$work/api/commits_$3_pulls"
}
jobs() { # run tested-commit [ledger]
  jq -nc --arg n "units-report ($2)" --arg l "Ledger ${3:-none}" '{total_count: 3,
    jobs: ([$n, "lane (core)", "gate"] | map({name: ., conclusion: "success", steps: [{name: "Set up job"}]}))}
    | .jobs[0].steps += [{name: $l}]' \
    > "$work/api/actions_runs_$1_jobs"
}
tested() { # tested-commit commit-with-its-files
  jq -nc --arg t "$(git -C "$work/origin" rev-parse "$2^{tree}")" '{tree: {sha: $t}}' > "$work/api/git_commits_$1"
}
main_is() { jq -nc --arg s "$1" '{object: {sha: $s}}' > "$work/api/git_ref_heads_main"; }
missing=''
reset() {
  rm -rf "$work/api" && mkdir "$work/api"
  missing=''
  main_run=$(run_json 1 ci.yml main workflow_dispatch "$P" success)
  pr_run=$(run_json 2 ci.yml h pull_request "$H" success)
  night=$(run_json 3 nightly.yml main schedule "$P" failure)
  ledger_run=$(run_json 4 unit-ledger.yml main workflow_run "$N" success)
  runs ci.yml "$pr_run" "$main_run"
  runs nightly.yml "$night"
  runs unit-ledger.yml "$ledger_run"
  local j
  for j in 1 2 3 6 9; do jobs "$j" "$T"; done
  tested "$T" "$M"
  tested "$U" "$N"
  pull 5 "$H" "$M"
  echo '[]' > "$work/api/commits_${N}_pulls"
  main_is "$M"
  echo '{"artifacts": [{"id": 40, "name": "unit-ledger", "expired": false}]}' > "$work/api/actions_runs_4_artifacts"
  rm -f "$work/new" && printf receipts > "$work/new" && (cd "$work" && python3 -m zipfile -c api/actions_artifacts_40_zip new)
}
check() { # name exit expected-lines [asked]
  local status=0
  rm -rf "$work/clone" "$work/temp" && mkdir "$work/temp"
  : > "$work/output"
  git clone -q "$work/origin" "$work/clone"
  (cd "$work/clone" && PATH="$work/bin:$PATH" STUB_API="$work/api" STUB_MISSING="$missing" GITHUB_REPOSITORY=owner/repo \
    RUNNER_TEMP="$work/temp" GITHUB_STEP_SUMMARY=/dev/null GITHUB_OUTPUT="$work/output" MITOS_GATE="$work/bin/gate" \
    .github/scripts/unit-ledger.sh) > "$work/out" 2>&1 || status=1
  if [ "$status" -ne "$2" ] || [ "$(grep -E '^(old|source) ' "$work/out" || true)" != "$3" ] ||
    [ "$(cat "$work/output")" != "${4:-}" ]
  then
    echo "FAIL $1 (exit $status)"; cat "$work/out" "$work/output"; exit 1
  fi
  echo "ok   $1"
}
nl=$'\n'
o="old receipts" a="source 1 success $P" n="source 3 failure $P" p="source 2 success $M"
all="$o$nl$a$nl$n$nl$p" no_pr="$o$nl$a$nl$n" no_ci="$o$nl$n$nl$p" fresh="old none$nl$a$nl$n$nl$p"

reset; check "main's runs, the merged pull request's run and the old ledger count" 0 "$all"

# Which runs on main count.
other_main() { runs ci.yml "$pr_run" "$1"; }
reset; other_main "$(run_json 9 ci.yml main workflow_dispatch "$P" success "" fork/repo)"
check "a fork's branch named main does not count" 0 "$no_ci"
reset; other_main "$(run_json 9 ci.yml topic workflow_dispatch "$P" success)"
check "another branch does not count" 0 "$no_ci"
reset; other_main "$(run_json 9 ci.yml main pull_request "$P" success)"
check "a pull request's run on a branch named main does not count as main's" 0 "$no_ci"
reset; other_main "$(run_json 9 other.yml main workflow_dispatch "$P" success)"
check "another workflow's run does not count" 0 "$no_ci"
reset; other_main "$(run_json 9 ci.yml main workflow_dispatch "$D" success)"
check "a run of a commit that main does not hold does not count" 0 "$no_ci"
reset; other_main "$(run_json 9 ci.yml main workflow_dispatch "$P" cancelled)"
check "a cancelled run is read, because one of its jobs may have failed" 0 "$o${nl}source 9 cancelled $P$nl$n$nl$p"
reset; other_main "$(run_json 9 ci.yml main workflow_dispatch "$P" cancelled)"
echo '{"total_count": 0, "jobs": []}' > "$work/api/actions_runs_9_jobs"
check "a run that was cancelled before any job is read" 0 "$o${nl}source 9 cancelled $P$nl$n$nl$p"
reset; other_main "$(jq -c '.id = 9 | .status = "in_progress"' <<< "$main_run")"
check "a run that has not ended does not count" 0 "$no_ci"
reset; other_main "$(run_json 9 ci.yml main workflow_dispatch "$P" failure 2026-12-25T00:59:59Z)"
check "a run that ended before the old ledger's run began does not count again" 0 "$no_ci"
reset; runs ci.yml "$pr_run" "$main_run" "$(run_json 9 ci.yml main workflow_dispatch "$N" failure)"
check "each run that ended since then counts" 0 "$o$nl$a${nl}source 9 failure $N$nl$n$nl$p"

# Which run of a pull request counts.
reset; tested "$T" "$D"; check "a run that tested other files than main's commit does not count" 0 "$no_pr"
reset; rm "$work/api/git_commits_$T"; check "a tested commit that GitHub does not know does not count" 0 "$no_pr"
reset; jobs 2 main; check "a run that names no commit does not count" 0 "$no_pr"
reset; runs ci.yml "$(run_json 9 ci.yml h pull_request "$H" success)" "$pr_run" "$main_run"; jobs 9 "$U"
check "of two runs of one head, the one that tested main's files counts" 0 "$all"
reset; runs ci.yml "$(run_json 9 ci.yml h pull_request "$H" cancelled)" "$pr_run" "$main_run"
jq -c '.jobs[2].conclusion = "failure"' "$work/api/actions_runs_9_jobs" > "$work/p" && mv "$work/p" "$work/api/actions_runs_9_jobs"
check "a run of the head whose gate did not pass is passed over" 0 "$all"
reset; runs ci.yml "$(jq -c '.status = "in_progress" | .conclusion = null' <<< "$pr_run")" "$main_run"
check "a run whose gate passed counts while a job that only warns is still open" 0 "${all/source 2 success/source 2 null}"
reset; runs ci.yml "$(run_json 2 ci.yml h pull_request "$G" success)" "$main_run"
check "a run of another head does not count" 0 "$no_pr"
reset; runs ci.yml "$(run_json 2 ci.yml h workflow_dispatch "$H" success)" "$main_run"
check "a run of the head that no pull request started does not count" 0 "$no_pr"
reset; jq -c '.[0].merge_commit_sha = "x"' "$work/api/commits_${M}_pulls" > "$work/p" && mv "$work/p" "$work/api/commits_${M}_pulls"
check "a pull request that another commit merged does not count" 0 "$no_pr"
reset; pull 5 "$H" "$M" fork/repo; check "a fork's pull request does not count" 0 "$no_pr"
reset; runs unit-ledger.yml "$(run_json 4 unit-ledger.yml main workflow_run "$P" success)"
runs ci.yml "$(run_json 6 ci.yml g pull_request "$G" success)" "$pr_run" "$main_run"; pull 6 "$G" "$N"; jobs 6 "$U"
check "each merge since the old ledger counts" 0 "$all${nl}source 6 success $N"

# The ledger that a pull request's run skipped suites by. Without it, its green lanes say too much.
used() { # name expected [jq on the run that wrote the ledger]
  jobs 2 "$T" 7
  run_json 7 unit-ledger.yml main workflow_run "$P" success | jq -c "${3:-.}" > "$work/api/actions_runs_7"
  echo '{"artifacts": [{"id": 70, "name": "unit-ledger", "expired": false}]}' > "$work/api/actions_runs_7_artifacts"
  printf used > "$work/new" && (cd "$work" && python3 -m zipfile -c api/actions_artifacts_70_zip new)
  [ -z "${GONE:-}" ] || rm "$work/api/$GONE"
  check "$1" 0 "$2"
}
reset; used "the ledger that a pull request's run skipped by goes with its run" "$all by used"
reset; used "a run that skipped by the file of another workflow does not count" "$no_pr" '.path = ".github/workflows/ci.yml"'
reset; used "a run that skipped by a ledger of another branch does not count" "$no_pr" '.head_branch = "topic"'
reset; used "a run that skipped by a ledger of a fork's main does not count" "$no_pr" '.head_repository.full_name = "fork/repo"'
reset; used "a run that skipped by a pull request's ledger does not count" "$no_pr" '.event = "pull_request"'
reset; GONE=actions_artifacts_70_zip used "a run that skipped by a ledger that is gone does not count" "$no_pr"
reset; jq -c '.jobs[0].steps = []' "$work/api/actions_runs_2_jobs" > "$work/p" && mv "$work/p" "$work/api/actions_runs_2_jobs"
check "a run that does not say which ledger it skipped by does not count" 0 "$no_pr"
reset; jq -c '.jobs[0].steps = [] | .jobs[1].steps = [{name: "Ledger none"}]' "$work/api/actions_runs_2_jobs" > "$work/p" && mv "$work/p" "$work/api/actions_runs_2_jobs"
check "another job cannot say it" 0 "$no_pr"

# Which suites a pull request's run skips.
suites=$'gate-test/A.lean\ntools/B.lean\n'
skip() { # name expected-outputs expected-question
  rm -rf "$work/clone" "$work/temp" "$work/asked" && mkdir "$work/temp"
  : > "$work/output"; : > "$work/asked"
  git clone -q "$work/origin" "$work/clone" && git -C "$work/clone" checkout -q --detach "$M"
  git -C "$work/clone" worktree add -q --detach "$work/temp/head" "$D"
  (cd "$work/clone" && PATH="$work/bin:$PATH" STUB_API="$work/api" STUB_SKIP="$suites" STUB_ASKED="$work/asked" \
    GITHUB_REPOSITORY=owner/repo RUNNER_TEMP="$work/temp" GITHUB_STEP_SUMMARY=/dev/null GITHUB_OUTPUT="$work/output" \
    MITOS_GATE="$work/bin/gate" .github/scripts/units-report.sh "$work/temp/head") > "$work/out" 2>&1 ||
    { echo "FAIL $1: it exits with an error"; cat "$work/out"; exit 1; }
  if [ "$(cat "$work/output")" != "$2" ] || [ "$(cat "$work/asked")" != "$3" ]; then
    echo "FAIL $1"; cat "$work/out" "$work/output" "$work/asked"; exit 1
  fi
  echo "ok   $1"
}
known() { jq -nc --arg s "$2" '{status: $s}' > "$work/api/compare_$1...main"; }
older() { runs unit-ledger.yml "$1" "$ledger_run"; known "$M" identical; known "$N" ahead; } # with a newer ledger run on M
newer() { # "<conclusion> [status]"
  local end status
  read -r end status <<< "$1"
  run_json 8 unit-ledger.yml main workflow_run "$M" "$end" | jq -c --arg s "${status:-completed}" '.status = $s | if $s == "completed" then . else .conclusion = null end'
}
holds() { echo "{\"artifacts\": [$1]}" > "$work/api/actions_runs_8_artifacts"; } # the artifacts of that run
eight='{"id": 80, "name": "unit-ledger", "expired": false}'
writes() { holds "$eight"; printf newer > "$work/new" && (cd "$work" && python3 -m zipfile -c api/actions_artifacts_80_zip new); }
chosen="skip=gate-test/A.lean tools/B.lean${nl}ledger=4" asked="asked receipts $M $D"
reset; known "$N" ahead; skip "main's newest ledger says which suites are skipped" "$chosen" "$asked"
reset; known "$N" ahead; suites='' skip "no suite has a receipt" "" "$asked"
reset; known "$N" diverged; skip "a ledger of a commit that is not on main is not used" "" ""
reset; older "$(newer skipped)"; skip "a ledger run that was skipped is passed over" "$chosen" "$asked"
for end in "cancelled completed" "open in_progress" "open queued"; do
  reset; older "$(newer "$end")"; holds ''; skip "a run that wrote no ledger is passed over ($end)" "$chosen" "$asked"
done
# The older ledger can hold a receipt of a suite that has failed since.
for end in success failure cancelled "open in_progress"; do
  reset; older "$(newer "$end")"; writes
  skip "the newest ledger counts, also when its run is not green ($end)" "${chosen/ledger=4/ledger=8}" "asked newer $M $D"
  reset; older "$(newer "$end")"; holds "${eight/false/true}"; skip "when it expired, no older one is used ($end)" "" ""
  reset; older "$(newer "$end")"; holds "$eight"; echo broken > "$work/api/actions_artifacts_80_zip"
  skip "when it does not unpack, no older one is used ($end)" "" ""
done
for end in success failure; do
  reset; older "$(newer "$end")"; holds ''; skip "when the newest run ended without one, no older one is used ($end)" "" ""
done
reset; older "$(newer success)"; skip "when its artifacts cannot be read, no older one is used" "" ""
reset; known "$N" ahead; STUB_SKIP_FAILS=1 skip "when the gate refuses the ledger, nothing is skipped" "" ""
reset; known "$N" ahead; STUB_LAKE=1 skip "when main's gate does not build, nothing is skipped" "" ""
reset; known "$N" ahead; echo broken > "$work/api/actions_artifacts_40_zip"; skip "when the ledger does not unpack, nothing is skipped" "" ""
reset; rm "$work/api/actions_workflows_unit-ledger.yml_runs"; skip "when GitHub does not answer, nothing is skipped" "" ""
for bad in "topic workflow_dispatch owner/repo" "main pull_request owner/repo" "main workflow_run fork/repo"; do
  read -r branch event from <<< "$bad"
  reset; known "$N" ahead; runs unit-ledger.yml "$(run_json 4 unit-ledger.yml "$branch" "$event" "$N" success "" "$from")"
  skip "nothing is skipped by a ledger of a $event run on $branch of $from" "" ""
done

# Which ledger counts.
for bad in "topic workflow_dispatch $N success" "main workflow_run $N failure" "main pull_request $N success" "main push $D success"; do
  read -r branch event at conclusion <<< "$bad"
  reset; runs unit-ledger.yml "$(run_json 4 unit-ledger.yml "$branch" "$event" "$at" "$conclusion")"
  check "a ledger of a $conclusion $event run on $branch at $(git -C "$work/origin" log -1 --format=%s "$at") does not count" 0 "$fresh"
done
for bad in '.name = "other"' '.expired = true'; do
  reset; jq -c ".artifacts[0] |= ($bad)" "$work/api/actions_runs_4_artifacts" > "$work/p" && mv "$work/p" "$work/api/actions_runs_4_artifacts"
  check "an artifact with $bad is no ledger" 0 "$fresh"
done
reset; echo broken > "$work/api/actions_artifacts_40_zip"
check "a ledger that does not unpack counts as none" 0 "$fresh"
reset; runs unit-ledger.yml; echo '{"workflow_runs": []}' > "$work/api/actions_workflows_unit-ledger.yml_runs"
runs ci.yml "$pr_run" "$main_run" "$(run_json 9 ci.yml main workflow_dispatch "$N" success)"
check "with no old ledger, only the newest run on main counts" 0 "$fresh"

# When main runs the units with no receipt.
reset; missing=u; check "a unit with no receipt starts a run" 0 "$all" run=true
reset; missing=u; main_is "$N"; check "no run is started when main has moved" 0 "$all"
reset; missing=u; runs ci.yml "$pr_run" "$main_run" "$(jq -c --arg m "$M" '.id = 9 | .status = "queued" | .head_sha = $m' <<< "$main_run")"
check "no run is started when the commit already has one on main" 0 "$all"

# The report of what a cache would have skipped. The commits are real here, because the script takes their files.
git config uploadpack.allowAnySHA1InWant true
attempt() { # run number conclusion tested-commit [more jq on the jobs]
  jq -c --arg c "$3" --argjson n "$2" '.conclusion = $c | .run_attempt = $n' "$work/api/actions_runs_$1" \
    > "$work/api/actions_runs_$1_attempts_$2"
  jobs "$1" "$4"
  jq -c "${5:-.}" "$work/api/actions_runs_$1_jobs" > "$work/api/actions_runs_$1_attempts_$2_jobs"
}
shadow_reset() {
  reset
  attempt 1 1 success x
  attempt 2 1 success "$D"
  attempt 3 1 failure x '.jobs[1].name = "full"'
}
shadow() { # name exit expected-lines
  local status=0
  rm -rf "$work/clone" "$work/temp" && mkdir -p "$work/temp/ledger"
  if [ -z "${NO_OLD:-}" ]; then printf receipts > "$work/temp/ledger/old"; echo 2026-12-25T01:00:00Z > "$work/temp/ledger/since"; fi
  git clone -q "$work/origin" "$work/clone"
  (cd "$work/clone" && PATH="$work/bin:$PATH" STUB_API="$work/api" GITHUB_REPOSITORY=owner/repo RUNNER_TEMP="$work/temp" \
    GITHUB_STEP_SUMMARY=/dev/null MITOS_GATE="$work/bin/gate" .github/scripts/unit-shadow.sh) > "$work/out" 2>&1 || status=1
  if [ "$status" -ne "$2" ] || [ "$(grep -E '^(compared|- |::warning)' "$work/out" || true)" != "$3" ]; then
    echo "FAIL $1 (exit $status)"; cat "$work/out"; exit 1
  fi
  echo "ok   $1"
}
c1="compared 1 success $P" c2="compared 2 success $D" c3="compared 3 failure $P"
missed_2="$c1$nl$c3$nl- run 2, attempt 1$nl::warning::1 runs are not compared"
shadow_reset; shadow "each run since the old ledger is compared, with the files that it tested" 0 "$c1$nl$c3$nl$c2"
[ "$(cut -f1-3 "$work/temp/ledger/shadow")" = $'ci.yml on main\t1\t1\nnightly.yml on main\t1\t3\npull request\t1\t2' ] ||
  { echo 'FAIL the lines of the report'; cat "$work/temp/ledger/shadow"; exit 1; }
shadow_reset; STUB_SUSPECT="lane (core)" shadow "a failed job that ran a unit with a receipt warns" 0 \
  "$c1$nl$c3$nl$c2$nl::warning::3 runs failed in a job that ran units which a cache of every unit would skip. Read their logs."
shadow_reset; jq -c '.run_attempt = 2' "$work/api/actions_runs_2" > "$work/p" && mv "$work/p" "$work/api/actions_runs_2"
attempt 2 1 failure "$D"; attempt 2 2 success "$D"
shadow "each attempt of a run is compared, so a second one hides no failure" 0 "$c1$nl$c3${nl}compared 2 failure $D$nl$c2"

# One pull request cannot stop the other runs from being read.
runs_last() { runs ci.yml "$pr_run" "$(run_json 6 ci.yml g pull_request "$G" success)" "$main_run"; attempt 6 1 success "$N"; }
c6="compared 6 success $N"
others="$c1$nl$c3$nl$c6$nl- run 2, attempt 1$nl::warning::1 runs are not compared"
shadow_reset; runs_last; STUB_BAD=2 shadow "a run whose files the gate does not read is named, and the next one is compared" 0 "$others"
shadow_reset; runs_last; attempt 2 1 success "$D" '.total_count = 101'
shadow "a run with more jobs than one list holds is named" 0 "$others"
shadow_reset; runs_last; attempt 2 1 success "$D" '.jobs[0].name = "a\tb"'
shadow "a run with a tab in a job's name is named" 0 "$others"
shadow_reset; runs_last; attempt 2 1 success "$T"
shadow "a run whose commit is gone is named" 0 "$others"
shadow_reset; attempt 2 1 success main; shadow "a run that names no commit is named" 0 "$missed_2"
grep -q '^it names no commit' "$work/out" || { echo 'FAIL the reason'; exit 1; }
shadow_reset; runs_last; STUB_SLOW=2 SHADOW_LIMIT=5 shadow "a run that takes too long is named, and the next one is compared" 0 "$others"
shadow_reset; SHADOW_BUDGET=0 shadow "when the time is used up, each run is named" 0 \
  "- run 1, attempt 1$nl- run 3, attempt 1$nl- run 2, attempt 1$nl::warning::3 runs are not compared"
shadow_reset; for k in 1 2 3 4 5 6; do attempt 2 "$k" success "$D"; done
jq -c '.run_attempt = 6' "$work/api/actions_runs_2" > "$work/p" && mv "$work/p" "$work/api/actions_runs_2"
shadow "the attempts after the fifth are named" 0 "$c1$nl$c3$nl$c2$nl$c2$nl$c2$nl$c2$nl$c2$nl- run 2, after attempt 5$nl::warning::1 runs are not compared"
shadow_reset; attempt 2 1 success "$D" '.jobs[0].steps = []'
shadow "a run from before CI skipped anything is compared" 0 "$c1$nl$c3$nl$c2"
shadow_reset; attempt 2 1 success "$D" '.jobs[0].steps = [{name: "Ledger 4"}]'
shadow "the ledger that a run skipped by goes with it" 0 "$c1$nl$c3$nl$c2 by receipts"
shadow_reset; echo '{}' > "$work/api/actions_runs_2"
shadow "a run whose record is wrong is named" 0 "$c1$nl$c3$nl- run 2$nl::warning::1 runs are not compared"
# GitHub's list is full of runs that began after the old ledger, and only the first of them counts here.
shadow_reset; jq -c '.workflow_runs += [range(48) as $n | .workflow_runs[0] | .head_repository.full_name = "fork/repo"]' \
  "$work/api/actions_workflows_ci.yml_runs" > "$work/p" && mv "$work/p" "$work/api/actions_workflows_ci.yml_runs"
shadow "a full list of runs is named" 0 "$c1$nl$c3$nl$c2$nl- each older run of a pull request, because the list holds only 50$nl::warning::1 runs are not compared"
shadow_reset; runs ci.yml "$pr_run" "$(run_json 9 ci.yml main workflow_dispatch "$D" success)"
shadow "a run of a commit that main does not hold is not compared" 0 "$c3$nl$c2"

shadow_reset; runs ci.yml "$(run_json 2 ci.yml h pull_request "$H" success "" fork/repo)" "$main_run"
shadow "a fork's run is not compared" 0 "$c1$nl$c3"
shadow_reset; attempt 2 1 cancelled "$D" '.jobs[1].conclusion = "skipped"'
shadow "a run in which no lane started is not compared" 0 "$c1$nl$c3"
shadow_reset; runs ci.yml "$(run_json 2 ci.yml h pull_request "$H" success 2026-12-25T00:59:59Z)" "$main_run"
shadow "a run that ended before the old ledger's run began is not compared" 0 "$c1$nl$c3"
shadow_reset; NO_OLD=1 shadow "with no old ledger nothing is compared" 0 ""

# Answers that are not whole, and errors.
reset; echo '{"total_count": 2, "jobs": [{"name": "lane (core)", "conclusion": "success"}]}' > "$work/api/actions_runs_1_jobs"
check "a list of jobs that is not whole fails" 1 ""
reset; jq -nc '{total_count: 1, jobs: [{name: "x\nlane (core)", conclusion: "success"}]}' > "$work/api/actions_runs_1_jobs"
check "a job name that holds a line break fails" 1 ""
for f in actions_workflows_ci.yml_runs actions_runs_2 actions_runs_2_jobs "commits_${M}_pulls" actions_workflows_unit-ledger.yml_runs; do
  reset; rm "$work/api/$f"; check "an API error on ${f/$M/main} fails" 1 ""
  reset; echo '{}' > "$work/api/$f"; check "a wrong answer on ${f/$M/main} fails" 1 ""
done
