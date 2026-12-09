#!/usr/bin/env bash
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
wf=$root/.github/workflows/ci.yml
lanes=$root/.github/scripts/ci-lane.sh
old=$root/.github/scripts/cheat-partition.sh

fail() { printf 'FAIL %s\n' "$*" >&2; exit 1; }
ok() { printf 'ok   %s\n' "$*"; }

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for job in rules build lane prove; do
  awk -v target="$job:" '
    /^  [a-z0-9-]+:$/ { inside = ($1 == target) }
    inside { print }
  ' "$wf" >"$work/$job"
done
fn() { awk -v f="$1() {" '$0 == f { in_ = 1; next } in_ && /^}/ { exit } in_ { print }' "$lanes"; }
fn cheat_run >"$work/cheat-run"
fn gate_tests >"$work/gate-tests"
fn lean_tests >"$work/lean-tests"
fn unpack_gate >"$work/unpack-gate"
fn jobs_succeeded >"$work/jobs-succeeded"
fn verify_selected >"$work/verify-selected"
fn prove >"$work/prove-fn"

[ ! -e "$old" ] || fail "cheat-partition.sh is still in the tree"
ok "the shell partition script is gone"

grep -qFx '        lane: ${{ fromJSON(needs.build.outputs.lanes) }}' "$work/lane" || fail "the lane matrix is not the build job's selection"
[ "$(bash "$lanes" --lanes | grep -E '^cheat-shard-' | tr '\n' ' ')" = 'cheat-shard-0 cheat-shard-1 cheat-shard-2 ' ] || fail "the cheat lanes are not cheat-shard 0, 1, 2"
grep -qx 'cheat_shards=3' "$lanes" || fail "the cheat lanes are not three shards"
grep -qx 'gate_test_shards=3' "$lanes" || fail "the gate-tests lanes are not three shards"
grep -qF -- '--shard "$1/$cheat_shards"' "$work/cheat-run" || fail "a shard does not call mitos-gate cheats --shard"
grep -q 'mapfile' "$work/cheat-run" && fail "the shard step still builds a bash name array"
grep -q 'cheat-partition.sh' "$wf" "$lanes" && fail "CI still calls cheat-partition.sh"
grep -q 'status=$?' "$work/cheat-run" || fail "the shard step does not keep the exit status"
grep -q 'shard-cases is empty' "$work/cheat-run" || fail "an empty shard-cases file would not fail the shard"
grep -q 'cat .lake/cheats/table.txt' "$work/cheat-run" || fail "a red shard does not print its table"
[ "$(sed -n '/cat .lake\/cheats\/table.txt/,$p' "$work/cheat-run" | grep -c 'return "$status"')" = 1 ] \
  || fail "the shard step does not end with its kept status after it hands over its logs"
grep -qFx '  tar -I zstd -xf "$RUNNER_TEMP/lake-tree.tar.zst" -C gate-bin --strip-components=3 .lake/build/bin/mitos-gate' "$work/unpack-gate" \
  || fail "prove is not given the build job's binary"
grep -qF '/\.elan/' "$lanes" || fail "the ldd guard does not refuse a toolchain library"
ok "lane shard, binary hand-over and empty-record check are present"

co=$(grep -cE 'uses: actions/checkout@(v4|11d5960a326750d5838078e36cf38b85af677262 # v4\.4\.0)$' "$wf")
pc=$(grep -c 'persist-credentials: false' "$wf")
if [ "$co" != 5 ] || [ "$pc" != 5 ]; then
  fail "checkout=$co persist-credentials=$pc, want 5 and 5"
fi
grep -q '^concurrency:' "$wf" && fail "ci.yml has a top-level concurrency group"
ok "checkouts and the absent top-level concurrency group match"

awk '
  /^  [a-z0-9-]+:$/ { job = $1; gsub(":", "", job) }
  /^    timeout-minutes:/ { print job, $2 }
' "$wf" >"$work/timeouts"
expect=$'cancel-superseded 5\nrules 10\nbuild 30\nlane 30\nprove 10\ngate 45\nscorecard-comment 5'
[ "$(cat "$work/timeouts")" = "$expect" ] || fail "timeouts are [$(cat "$work/timeouts")]"
awk '
  /^jobs:$/ { jobs = 1; next }
  jobs && /^  [^[:space:]#]/ { sub(/:$/, "", $1); print $1 }
' "$wf" >"$work/jobs"
printf '%s\n' "$expect" | cut -d ' ' -f 1 >"$work/expected-jobs"
cmp -s "$work/jobs" "$work/expected-jobs" || fail "CI job list differs from the pinned jobs"
ok "job timeouts match the agreed minutes"

awk '
  /^  gate:$/ { g = 1; next }
  /^  [a-z0-9-]+:$/ { g = 0 }
  g { print }
' "$wf" >"$work/gate"
[ "$(grep -E '^    (needs|if):' "$work/gate")" = $'    needs: [prove]\n    if: always()' ] \
  || fail "gate must need exactly prove and run always(), so no path skips it and a skip would count as passed"
grep -Eq '^ +(if|continue-on-error):' <(grep -v '^    if: always()$' "$work/gate") \
  && fail "a gate step is conditional or hides a failure"
[ "$(grep -E '^    (needs|if):' "$work/prove")" = $'    needs: [rules, build, lane]\n    if: always() && needs.build.result != \x27skipped\x27' ] \
  || fail "prove must need rules, build and lane, run after a failed or cancelled one, and skip only with build"
awk '
  /^      - name: Every job succeeded, the run log holds, and every lane family build selected has its evidence$/ { inside = 1; print; next }
  inside && /^      - / { exit }
  inside { print }
' "$work/prove" >"$work/prove-step"
[ "$(cat "$work/prove-step")" = "$(cat <<'EOF4'
      - name: Every job succeeded, the run log holds, and every lane family build selected has its evidence
        env:
          RULES: ${{ needs.rules.result }}
          BUILD: ${{ needs.build.result }}
          LANES: ${{ needs.lane.result }}
          SELECTED: ${{ needs.build.outputs.lanes }}
          EVENT_NAME: ${{ github.event_name }}
          BASE_REF: ${{ github.base_ref }}
        run: .github/scripts/ci-lane.sh prove
EOF4
)" ] || fail "prove's step is not the exact env and the one script call"
[ "$(grep -cE '^          (BUILD|LANES|RULES): ' "$work/prove")" = 3 ] \
  || fail "prove sets a job result variable other than from needs"
while IFS= read -r line; do
  grep -qFx "$line" "$work/jobs-succeeded" || fail "prove does not check every job result: $line"
done <<'EOF2'
  [ "$RULES" = success ] || { echo "::error::rules ended $RULES"; return 1; }
  [ "$BUILD" = success ] || { echo "::error::build ended $BUILD"; return 1; }
    [ "$LANES" = success ] || { echo "::error::a lane ended $LANES"; return 1; }
EOF2
[ "$(grep -n 'jobs_succeeded$' "$work/prove-fn" | cut -d: -f1)" -lt "$(grep -n 'verify_selected$' "$work/prove-fn" | cut -d: -f1)" ] \
  || fail "prove checks the job results after aggregation"
grep -qFx '    gate-bin/mitos-gate cheats aggregate --checks "$BUILD" --shards "$LANES" --merged merged "${dirs[@]}"' "$work/verify-selected" \
  || fail "prove does not give both job results to the aggregate"
grep -qF 'gate-bin/mitos-gate cheats aggregate' "$work/verify-selected" || fail "prove does not run the aggregate"
grep -qFx '  chmod +x gate-bin/mitos-gate' "$work/unpack-gate" \
  || fail "prove does not mark gate-bin/mitos-gate executable"
grep -qFx '    gate-bin/mitos-gate suites verify --job "lane=$LANES" --shards "$gate_test_shards" "${dirs[@]}"' "$work/verify-selected" \
  || fail "prove does not validate the gate-tests records with mitos-gate suites verify, with the lane result and every shard"
grep -qFx '    mapfile -t dirs < <(shard_dirs gate-test-logs gate-tests "$gate_test_shards")' "$work/verify-selected" \
  || fail "prove does not validate all three gate-tests artifacts"
grep -qFx '          pattern: gate-tests-*' "$work/prove" || fail "prove does not download the gate-tests artifacts"
grep -qFx '          pattern: cheat-shard-*' "$work/prove" || fail "prove does not download the cheat shard logs"
grep -q 'gate-tests.py verify' "$wf" && fail "ci.yml still calls gate-tests.py verify"
[ "$(grep -c 'gate-bin/mitos-gate suites verify' "$work/verify-selected")" = 3 ] \
  || fail "prove must run suites verify exactly three times, once each for gate-tests, lean-tests and run-tests"
[ "$(grep -cE -- 'suites verify --prefix ' "$work/verify-selected")" = 2 ] \
  || fail "prove must name a prefix only for lean-tests and run-tests, so the gate-tests call keeps its default"
[ "$(grep -n 'unpack_gate$' "$work/prove-fn" | cut -d: -f1)" -lt "$(grep -n 'verify_selected$' "$work/prove-fn" | cut -d: -f1)" ] \
  || fail "prove marks mitos-gate executable after suites verify"
[ "$(grep -n 'gate-bin/mitos-gate suites verify' "$work/verify-selected" | tail -1 | cut -d: -f1)" -lt \
  "$(grep -n 'gate-bin/mitos-gate cheats aggregate' "$work/verify-selected" | cut -d: -f1)" ] \
  || fail "prove validates gate-tests or lean-tests after aggregation"
grep -Eq '^      (- |  )(if|continue-on-error):' "$work/prove" \
  && fail "a prove step is conditional or hides a failure"
grep -qFx 'set -euo pipefail' "$lanes" || fail "ci-lane.sh does not set -euo pipefail, so a failed prove check would not stop prove"
grep -qFx '    gate-bin/mitos-gate suites verify --prefix lean-tests --job "lane=$LANES" --shards "$lean_test_shards" "${dirs[@]}"' "$work/verify-selected" \
  || fail "prove does not verify the one lean-tests shard with mitos-gate suites verify --prefix lean-tests"
grep -qFx '    mapfile -t dirs < <(shard_dirs lean-test-logs lean-tests "$lean_test_shards")' "$work/verify-selected" \
  || fail "prove does not read the lean-tests artifacts it verifies"
grep -qFx '          pattern: lean-tests-*' "$work/prove" || fail "prove does not download the lean-tests artifacts"
grep -qFx '          path: lean-test-logs' "$work/prove" || fail "prove does not keep the lean-tests artifacts apart"
grep -qFx '    gate-bin/mitos-gate suites verify --prefix run-tests --job "lane=$LANES" --shards 1 run-test-logs/run-tests-0' "$work/verify-selected" \
  || fail "prove does not verify the run/ record with mitos-gate suites verify --prefix run-tests"
grep -qFx '          pattern: run-tests-*' "$work/prove" || fail "prove does not download the run/ record"
grep -qFx '          path: run-test-logs' "$work/prove" || fail "prove does not keep the run/ record apart"
grep -qFx '          fetch-depth: 0' "$work/prove" || fail "prove lost full history, so the run log cannot find its merge base"
ok "prove needs every job and validates shell evidence before native aggregation"
grep -q 'name: cheat-logs' "$work/prove" || fail "prove does not upload cheat-logs"
grep -qE '^ {8}if: always\(\)' "$work/prove" && fail "prove uploads cheat-logs on a failed corpus"
grep -q 'cheat-partition.sh' "$work/prove" && fail "prove still runs the shell script"
for f in selected_lanes jobs_succeeded unpack_gate shard_dirs verify_selected runlog prove; do
  fn "$f" | grep -Eq 'lake |elan |LD_LIBRARY_PATH|\bldd\b' && fail "$f builds or packs Lean, and prove has no toolchain"
done
grep -Eq 'lake |elan |LD_LIBRARY_PATH|\bldd\b' "$work/prove" && fail "prove builds or packs Lean"
ok "gate cannot be skipped, and prove runs the build job's binary"

grep -q 'Cheat corpus is rejected' "$work/lane" "$lanes" && fail "a shard step is named like the corpus step"
grep -qFx '        if: always()' "$work/lane" || fail "a lane's evidence upload does not keep if: always()"
[ "$(grep -cE '^        (if|continue-on-error):' "$work/lane")" = 2 ] && [ "$(grep -cFx '        if: always()' "$work/lane")" = 2 ] \
  || fail "a lane step other than the two evidence uploads is conditional or hides a failure"
[ "$(grep -A1 -Fx '      - name: Lane ${{ matrix.lane }}' "$work/lane")" = $'      - name: Lane ${{ matrix.lane }}\n        run: .github/scripts/ci-lane.sh "$LANE"' ] \
  || fail "the lane step is not the bare, unconditional ci-lane.sh call"
grep -qFx '          name: ${{ matrix.lane }}' "$work/lane" || fail "a lane's evidence is not named after the lane"
grep -qFx '          path: ${{ runner.temp }}/out' "$work/lane" || fail "lane evidence can come from the tree, and so from a cache"
grep -qFx '          name: run-tests-0' "$work/lane" || fail "the run/ record is not handed to prove as run-tests-0"
grep -qFx '          path: ${{ runner.temp }}/run-out' "$work/lane" || fail "the run/ record can come from the tree, and so from a cache"
grep -qFx '          retention-days: 7' "$work/lane" || fail "the lane evidence lost short retention-days"
ok "shard logs upload on a red run and no shard step wears the corpus name"

[ "$(bash "$lanes" --lanes | grep -E '^(gate-tests|lean-tests)-' | tr '\n' ' ')" = 'gate-tests-0 gate-tests-1 gate-tests-2 lean-tests-0 ' ] \
  || fail "the gate-tests and lean-tests lanes changed"
grep -qx 'lean_test_shards=1' "$lanes" || fail "the lean-tests lanes are not one shard"
[ "$(grep -c 'step ' "$work/lean-tests")" = 2 ] || fail "lean-tests runs other than lake test and the run/ suites"
grep -qFx '  step "The run/ suites (lake --dir run test)" lake --dir run test -- --record-dir "$RUNNER_TEMP/run-out"' "$work/lean-tests" \
  || fail "lean-tests does not run the run/ suites into the record that prove reads"
grep -qFx '  step "Lean test shard $1 of $lean_test_shards (lake test)" lake test -- --jobs 4 --shard "$1/$lean_test_shards" --record-dir "$out"' "$work/lean-tests" \
  || fail "lean-tests does not run lake test on its shard into the lane evidence"
grep -qFx '      fail-fast: false' "$work/lane" || fail "a lane stops the other lanes"
grep -qFx '          fetch-depth: 0' "$work/lane" || fail "the lanes lost full history"
grep -qFx '      contents: read' "$work/lane" || fail "the lanes lost contents read"
grep -q 'lake build' "$work/lane" && fail "a lane builds in YAML; it takes this run's tree"
[ "$(grep -c 'step "Gate suite shard ' "$work/gate-tests")" = 1 ] || fail "gate-tests runs its shard other than once"
grep -qFx '  step "Gate suite shard $1 of $gate_test_shards" python3 -I .github/scripts/gate-tests.py run --shard "$1/$gate_test_shards" --out "$out"' "$work/gate-tests" \
  || fail "gate-tests executor changed or can skip"
[ "$(grep -c 'gate-tests.test.py' "$lanes")" = 1 ] || fail "CI does not test the gate-tests protocol exactly once"
grep -q 'for t in gate/\*-test.sh' "$wf" "$lanes" && fail "CI still runs the serial suite loop"
grep -q 'continue-on-error:' "$wf" && fail "a job hides a failure"
[ "$(grep -cE '^    if: ' "$work/build")" = 1 ] && grep -qx '    if: >-' "$work/build" || fail "build carries no event rule"
[ "$(grep -E '^    (needs|if):' "$work/lane")" = $'    needs: build\n    if: needs.build.outputs.lanes != \x27[]\x27' ] \
  || fail "lane must need build, carry no event rule of its own, and run only when build selected a lane"
grep -qFx '          fetch-depth: 2' "$work/build" || fail "build lost the two commits that select diffs"
awk '
  /^  scorecard-comment:$/ { s = 1; next }
  /^  [a-z0-9-]+:$/ { s = 0 }
  s { print }
' "$wf" >"$work/scorecard"
grep -qFx '    needs: [build, prove]' "$work/scorecard" || fail "the scorecard comment does not read build's selection"
grep -qFx "      contains(fromJSON(needs.build.outputs.lanes), 'eval')" "$work/scorecard" \
  || fail "the scorecard comment is not posted only by a run that selected the eval lane"
[ "$(grep -E '^    (needs|if):' "$work/rules")" = $'    needs: [build]\n    if: ${{ !cancelled() && needs.build.result != \x27skipped\x27 }}' ] \
  || fail "rules must follow build: run after a red build too, and be skipped with it on a label event"
[ "$(grep -c "github.event.action != 'labeled' &&" "$wf")" = 1 ] || fail "the event rule was copied to another job"
ok "gate-tests isolated execution, artifacts and the one event rule are pinned"

grep -q 'would be empty, and mitos-gate cheats with no names runs the whole corpus' \
  "$root/gate/MitosGate/CheatsShard.lean" || fail "the empty-shard refusal is not in Lean"
ok "the empty-shard refusal is the Lean sentence"

echo "cheat-shard: done"
