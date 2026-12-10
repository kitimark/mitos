#!/usr/bin/env bash
# What this pins: ci-lane.sh as bash text, namely the cheat-shard, gate-tests, lean-tests and prove
# functions that CI runs. The shape of ci.yml (the job list and timeouts, the gate, prove, lane,
# build, rules and scorecard jobs, the checkouts) is `mitos-gate workflow ci-shape`, whose cases are
# `lake test -- --suite WorkflowCiShape`, so no assertion runs in both places.
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
lanes=$root/.github/scripts/ci-lane.sh

fail() { printf 'FAIL %s\n' "$*" >&2; exit 1; }
ok() { printf 'ok   %s\n' "$*"; }

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
fn() { awk -v f="$1() {" '$0 == f { in_ = 1; next } in_ && /^}/ { exit } in_ { print }' "$lanes"; }
fn cheat_run >"$work/cheat-run"
fn gate_tests >"$work/gate-tests"
fn lean_tests >"$work/lean-tests"
fn unpack_gate >"$work/unpack-gate"
fn jobs_succeeded >"$work/jobs-succeeded"
fn verify_selected >"$work/verify-selected"
fn prove >"$work/prove-fn"

[ "$(bash "$lanes" --lanes | grep -E '^cheat-shard-' | tr '\n' ' ')" = 'cheat-shard-0 cheat-shard-1 cheat-shard-2 ' ] || fail "the cheat lanes are not cheat-shard 0, 1, 2"
grep -qx 'cheat_shards=3' "$lanes" || fail "the cheat lanes are not three shards"
grep -qx 'gate_test_shards=3' "$lanes" || fail "the gate-tests lanes are not three shards"
grep -qF -- '--shard "$1/$cheat_shards"' "$work/cheat-run" || fail "a shard does not call mitos-gate cheats --shard"
grep -q 'mapfile' "$work/cheat-run" && fail "the shard step still builds a bash name array"
grep -q 'cheat-partition.sh' "$lanes" && fail "CI still calls cheat-partition.sh"
grep -q 'status=$?' "$work/cheat-run" || fail "the shard step does not keep the exit status"
grep -q 'shard-cases is empty' "$work/cheat-run" || fail "an empty shard-cases file would not fail the shard"
grep -q 'cat .lake/cheats/table.txt' "$work/cheat-run" || fail "a red shard does not print its table"
[ "$(sed -n '/cat .lake\/cheats\/table.txt/,$p' "$work/cheat-run" | grep -c 'return "$status"')" = 1 ] \
  || fail "the shard step does not end with its kept status after it hands over its logs"
grep -qFx '  tar -I zstd -xf "$RUNNER_TEMP/lake-tree.tar.zst" -C gate-bin --strip-components=3 .lake/build/bin/mitos-gate' "$work/unpack-gate" \
  || fail "prove is not given the build job's binary"
grep -qF '/\.elan/' "$lanes" || fail "the ldd guard does not refuse a toolchain library"
ok "lane shard, binary hand-over and empty-record check are present"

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
[ "$(grep -c 'gate-bin/mitos-gate suites verify' "$work/verify-selected")" = 3 ] \
  || fail "prove must run suites verify exactly three times, once each for gate-tests, lean-tests and run-tests"
[ "$(grep -cE -- 'suites verify --prefix ' "$work/verify-selected")" = 2 ] \
  || fail "prove must name a prefix only for lean-tests and run-tests, so the gate-tests call keeps its default"
[ "$(grep -n 'unpack_gate$' "$work/prove-fn" | cut -d: -f1)" -lt "$(grep -n 'verify_selected$' "$work/prove-fn" | cut -d: -f1)" ] \
  || fail "prove marks mitos-gate executable after suites verify"
[ "$(grep -n 'gate-bin/mitos-gate suites verify' "$work/verify-selected" | tail -1 | cut -d: -f1)" -lt \
  "$(grep -n 'gate-bin/mitos-gate cheats aggregate' "$work/verify-selected" | cut -d: -f1)" ] \
  || fail "prove validates gate-tests or lean-tests after aggregation"
grep -qFx 'set -euo pipefail' "$lanes" || fail "ci-lane.sh does not set -euo pipefail, so a failed prove check would not stop prove"
grep -qFx '    gate-bin/mitos-gate suites verify --prefix lean-tests --job "lane=$LANES" --shards "$lean_test_shards" "${dirs[@]}"' "$work/verify-selected" \
  || fail "prove does not verify the one lean-tests shard with mitos-gate suites verify --prefix lean-tests"
grep -qFx '    mapfile -t dirs < <(shard_dirs lean-test-logs lean-tests "$lean_test_shards")' "$work/verify-selected" \
  || fail "prove does not read the lean-tests artifacts it verifies"
grep -qFx '    gate-bin/mitos-gate suites verify --prefix run-tests --job "lane=$LANES" --shards 1 run-test-logs/run-tests-0' "$work/verify-selected" \
  || fail "prove does not verify the run/ record with mitos-gate suites verify --prefix run-tests"
ok "prove needs every job and validates shell evidence before native aggregation"
for f in selected_lanes jobs_succeeded unpack_gate shard_dirs verify_selected runlog prove; do
  fn "$f" | grep -Eq 'lake |elan |LD_LIBRARY_PATH|\bldd\b' && fail "$f builds or packs Lean, and prove has no toolchain"
done
ok "gate cannot be skipped, and prove runs the build job's binary"

grep -q 'Cheat corpus is rejected' "$lanes" && fail "a shard step is named like the corpus step"
[ "$(bash "$lanes" --lanes | grep -E '^(gate-tests|lean-tests)-' | tr '\n' ' ')" = 'gate-tests-0 gate-tests-1 gate-tests-2 lean-tests-0 ' ] \
  || fail "the gate-tests and lean-tests lanes changed"
grep -qx 'lean_test_shards=1' "$lanes" || fail "the lean-tests lanes are not one shard"
[ "$(grep -c 'step ' "$work/lean-tests")" = 2 ] || fail "lean-tests runs other than lake test and the run/ suites"
grep -qFx '  step "The run/ suites (lake --dir run test)" lake --dir run test -- --record-dir "$RUNNER_TEMP/run-out"' "$work/lean-tests" \
  || fail "lean-tests does not run the run/ suites into the record that prove reads"
grep -qFx '  step "Lean test shard $1 of $lean_test_shards (lake test)" lake test -- --jobs 4 --shard "$1/$lean_test_shards" --record-dir "$out"' "$work/lean-tests" \
  || fail "lean-tests does not run lake test on its shard into the lane evidence"
[ "$(grep -c 'step "Gate suite shard ' "$work/gate-tests")" = 1 ] || fail "gate-tests runs its shard other than once"
grep -qFx '  step "Gate suite shard $1 of $gate_test_shards" python3 -I .github/scripts/gate-tests.py run --shard "$1/$gate_test_shards" --out "$out"' "$work/gate-tests" \
  || fail "gate-tests executor changed or can skip"
[ "$(grep -c 'gate-tests.test.py' "$lanes")" = 1 ] || fail "CI does not test the gate-tests protocol exactly once"
grep -q 'for t in gate/\*-test.sh' "$lanes" && fail "CI still runs the serial suite loop"
ok "gate-tests isolated execution and the lean-tests lane are pinned"
echo "cheat-shard: done"
