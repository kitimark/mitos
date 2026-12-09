#!/usr/bin/env bash
# Lean-free test of ci-lane.sh prove (rules job): prove checks that every job succeeded, runs the run-log
# check and verifies the evidence of each lane family that is selected, and it fails closed on a bad
# selection. Today prove selects every lane itself, so the helpers are run on their own with other
# selections: the day build selects lanes, they are the code that reads what it passes. A stub gate
# binary records the calls it gets, so the test needs no build and no toolchain.
set -euo pipefail
here=$(cd "$(dirname "$0")/../.." && pwd)
fail() { printf 'FAIL %s\n' "$*" >&2; exit 1; }
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
all=$(bash "$here/.github/scripts/ci-lane.sh" --lanes | jq -Rnc '[inputs]')
expect() { [ "$2" = "$3" ] || fail "$1: got $2, expected $3"; }

# The stub gate binary: it appends its arguments to calls, writes the merged cheat logs on an aggregate
# unless NO_MERGED is set, and exits 1 on the verb in STUB_FAIL (the first word of its arguments).
stub_gate() {  # FILE
  printf '%s\n' '#!/bin/sh' 'echo "$*" >> calls' \
    '[ "$1" != "${STUB_FAIL:-}" ] || exit 1' \
    'case "$1 $2" in "cheats aggregate") [ -n "${NO_MERGED:-}" ] || { mkdir -p merged; : > merged/x.log; } ;; esac' \
    'case "$1" in runlog) while [ $# -gt 0 ]; do [ "$1" != --base ] || { (cd "$2" && find . -type f | sort) >> base-files; }; shift; done ;; esac' \
    > "$1"
  chmod +x "$1"
}

# --- the helpers, one by one ---------------------------------------------------------------------
# prove has no toolchain: the helpers run the gate binary that the build job linked. Prove's own
# selection is set in prove(), so these calls choose the selection that they test.
mkdir -p "$work/p/gate-bin" && cd "$work/p"
stub_gate gate-bin/mitos-gate
sed -n '/^gate_test_shards=/p; /^lean_test_shards=/p; /^cheat_shards=/p; /^selected_lanes() {/,/^}/p; /^jobs_succeeded() {/,/^}/p;
  /^shard_dirs() {/,/^}/p; /^verify_selected() {/,/^}/p' "$here/.github/scripts/ci-lane.sh" > funcs.sh
prove_with() {  # LANES SELECTED [NO_MERGED]: pass or fail, and the calls. SELECTED "<unset>" leaves it unset.
  : > calls && rm -rf merged
  if RULES=${RULES_V-success} BUILD=${BUILD_V-success} LANES=$1 SELECTED=$2 NO_MERGED=${3:-} bash -c \
    'set -euo pipefail; [ "$SELECTED" != "<unset>" ] || unset SELECTED; source ./funcs.sh; ( jobs_succeeded ); ( verify_selected )' > /dev/null 2>&1
  then echo "pass $(wc -l < calls)"; else echo "fail"; fi
}
expect "no lane selected and none ran" "$(prove_with skipped '[]')" "pass 0"
expect "no lane selected but the lane job ran" "$(prove_with success '[]')" "fail"
expect "a selected lane was skipped" "$(prove_with skipped '["core"]')" "fail"
expect "every lane: gate-tests, lean-tests, run-tests and cheats are verified" "$(prove_with success "$all")" "pass 4"
expect "the shell records are verified, each over every shard, before the native aggregate" "$(cat calls)" \
"suites verify --job lane=success --shards 3 gate-test-logs/gate-tests-0 gate-test-logs/gate-tests-1 gate-test-logs/gate-tests-2
suites verify --prefix lean-tests --job lane=success --shards 1 lean-test-logs/lean-tests-0
suites verify --prefix run-tests --job lane=success --shards 1 run-test-logs/run-tests-0
cheats aggregate --checks success --shards success --merged merged shards/cheat-shard-0 shards/cheat-shard-1 shards/cheat-shard-2"
expect "the eval lane alone has no evidence to verify" "$(prove_with success '["eval"]')" "pass 0"
expect "one gate-tests lane is enough to verify the family over every shard" "$(prove_with success '["gate-tests-1"]')" "pass 1"
expect "and it is called over every shard" "$(cat calls)" \
"suites verify --job lane=success --shards 3 gate-test-logs/gate-tests-0 gate-test-logs/gate-tests-1 gate-test-logs/gate-tests-2"
expect "a shard number of two digits belongs to its family" "$(prove_with success '["gate-tests-10"]')" "pass 1"
expect "a family prove does not know fails" "$(prove_with success '["new-lane-0"]')" "fail"
# A selection that is not one list of strings verified nothing before: an empty or lost output, an
# object, a list with spaces (compared as a string with '[]'), a nested list, two values, null, a string.
for bad in '' '{}' '[ ]' '[["core"]]' '[] []' 'null' '"core"' 'nope' '<unset>'; do
  expect "lane job ran, selection '$bad'" "$(prove_with success "$bad")" "fail"
done
for bad in '' '{}' '[["core"]]' '[] []' 'null' '"core"' 'nope' '<unset>'; do
  expect "lane job skipped, selection '$bad'" "$(prove_with skipped "$bad")" "fail"
done
expect "an empty list with spaces is the empty list" "$(prove_with skipped '[ ]')" "pass 0"
# Every job result that is not success fails, rules and build first, and nothing is verified after it.
for status in failure cancelled skipped timed_out '' unknown Success; do
  expect "rules ended '$status'" "$(RULES_V=$status prove_with success "$all")" "fail"
  expect "build ended '$status'" "$(BUILD_V=$status prove_with success "$all")" "fail"
  [ "$status" = skipped ] || expect "a lane ended '$status'" "$(prove_with "$status" "$all")" "fail"
done
expect "a lane ended 'skipped' while every lane is selected" "$(prove_with skipped "$all")" "fail"
# The evidence is checked against the real job results: a lane result that is not success reaches every
# suites verify and the aggregate, and so does the build result.
expect "every verify call gets the lane result and the aggregate both results, not a constant" \
  "$(: > calls; rm -rf merged; LANES=cancelled BUILD=timed_out SELECTED=$all bash -c 'set -euo pipefail; source ./funcs.sh; ( verify_selected )' > /dev/null 2>&1; cat calls)" \
"suites verify --job lane=cancelled --shards 3 gate-test-logs/gate-tests-0 gate-test-logs/gate-tests-1 gate-test-logs/gate-tests-2
suites verify --prefix lean-tests --job lane=cancelled --shards 1 lean-test-logs/lean-tests-0
suites verify --prefix run-tests --job lane=cancelled --shards 1 run-test-logs/run-tests-0
cheats aggregate --checks timed_out --shards cancelled --merged merged shards/cheat-shard-0 shards/cheat-shard-1 shards/cheat-shard-2"
expect "verify_selected needs the lane result" \
  "$(env -u LANES SELECTED='["core"]' BUILD=success bash -c 'set -euo pipefail; source ./funcs.sh; ( verify_selected )' > /dev/null 2>&1 && echo pass || echo fail)" "pass"
expect "verify_selected needs the lane result when a family has evidence" \
  "$(env -u LANES SELECTED='["gate-tests-0"]' BUILD=success bash -c 'set -euo pipefail; source ./funcs.sh; ( verify_selected )' > /dev/null 2>&1 && echo pass || echo fail)" "fail"
# A failing check of the stub stops the helper.
for verb in suites cheats; do
  expect "a failing $verb call fails the helper" \
    "$(STUB_FAIL=$verb prove_with success "$all")" "fail"
done
# The cheat artifact upload fails on an empty folder too, so the aggregate's merged logs are checked here.
expect "cheat shards selected and the aggregate wrote no merged logs" "$(prove_with success '["cheat-shard-0"]' 1)" "fail"
expect "cheat shards selected and the aggregate wrote its merged logs" "$(prove_with success '["cheat-shard-0"]')" "pass 1"
printf 'ok   prove verifies each selected family and fails closed on a bad selection or a bad job result\n'

# --- prove, end to end, on a stub binary in a scratch checkout ---------------------------------------
# The verb as ci.yml runs it: the job results, the event and the base ref in the environment, the tree
# that the build job packed in $RUNNER_TEMP, and no selection from the workflow.
scratch() {  # a checkout that holds ci-lane.sh and the packed stub binary
  cd "$work" && rm -rf "$work/e" && mkdir -p "$work/e/.github/scripts" "$work/e/stage/.lake/build/bin" "$work/e/tmp"
  cp "$here/.github/scripts/ci-lane.sh" "$work/e/.github/scripts/"
  stub_gate "$work/e/stage/.lake/build/bin/mitos-gate"
  chmod -x "$work/e/stage/.lake/build/bin/mitos-gate"  # prove marks the unpacked binary executable
  tar -I zstd -cf "$work/e/tmp/lake-tree.tar.zst" -C "$work/e/stage" .lake/build/bin/mitos-gate
  mkdir -p "$work/e/ops/runs"
  cd "$work/e" && git init -q -b main && git config user.email t@t && git config user.name t
}
prove_run() {  # [VAR=VALUE...]: pass or fail
  rm -rf calls base-files merged
  if env RUNNER_TEMP="$work/e/tmp" RULES=success BUILD=success LANES=success EVENT_NAME=push BASE_REF=main "$@" \
    bash .github/scripts/ci-lane.sh prove > "$work/e/log" 2>&1
  then echo pass; else echo fail; fi
}
scratch
expect "prove passes on a push, and runs the log check then every family's evidence" "$(prove_run)" pass
expect "the calls, in order" "$(cat calls)" \
"runlog --head ops/runs
suites verify --job lane=success --shards 3 gate-test-logs/gate-tests-0 gate-test-logs/gate-tests-1 gate-test-logs/gate-tests-2
suites verify --prefix lean-tests --job lane=success --shards 1 lean-test-logs/lean-tests-0
suites verify --prefix run-tests --job lane=success --shards 1 run-test-logs/run-tests-0
cheats aggregate --checks success --shards success --merged merged shards/cheat-shard-0 shards/cheat-shard-1 shards/cheat-shard-2"
# No selection reaches prove from the workflow, and one that arrives is ignored: prove selects every lane.
for sel in '' '{}' '[ ]' '[]' '["eval"]' nope; do
  expect "a selection '$sel' in the environment does not narrow prove" "$(prove_run SELECTED="$sel")" pass
  expect "and every family is still verified" "$(wc -l < calls)" 5
done
expect "a lane that failed fails prove before anything runs" "$(prove_run LANES=failure)" fail
expect "and nothing ran" "$(wc -l 2>/dev/null < calls || echo 0)" 0
expect "a lane that was skipped fails prove" "$(prove_run LANES=skipped)" fail
expect "a build that failed fails prove" "$(prove_run BUILD=failure)" fail
expect "rules that failed fail prove" "$(prove_run RULES=failure)" fail
expect "a cancelled lane fails prove" "$(prove_run LANES=cancelled)" fail
expect "the run-log check fails prove" "$(prove_run STUB_FAIL=runlog)" fail
expect "and no evidence is verified after it" "$(wc -l < calls)" 1
expect "a failed suites verify fails prove" "$(prove_run STUB_FAIL=suites)" fail
expect "a failed corpus fails prove" "$(prove_run STUB_FAIL=cheats)" fail
expect "an aggregate that wrote no merged logs fails prove" "$(prove_run NO_MERGED=1)" fail
rm -f "$work/e/tmp/lake-tree.tar.zst"
expect "a run without the build job's tree fails prove" "$(prove_run)" fail
printf 'ok   ci-lane.sh prove runs on every lane, ignores a selection, and fails closed\n'

# The run log on a pull request is checked against the merge base's ops/runs, which prove has the history for.
scratch
mkdir -p ops/runs/2026-12-09 && echo '{}' > ops/runs/2026-12-09/a-pr-owner-1.json && git add -A && git commit -qm base
git update-ref refs/remotes/origin/main HEAD
echo '{}' > ops/runs/2026-12-09/b-pr-owner-1.json && git add -A && git commit -qm head
expect "prove passes on a pull request" "$(prove_run EVENT_NAME=pull_request)" pass
expect "the log check gets the merge base's ops/runs as --base" "$(sed -n 1p calls | sed "s|$work/e/tmp|TMP|")" "runlog --base TMP/runlog-base/ops/runs --head ops/runs"
expect "and that folder holds the base's records, not the head's" "$(cat base-files)" "./2026-12-09/a-pr-owner-1.json"
printf 'ok   prove checks the run log against the merge base on a pull request\n'
