#!/usr/bin/env bash
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
wf=$root/.github/workflows/ci.yml
old=$root/.github/scripts/cheat-partition.sh

fail() { printf 'FAIL %s\n' "$*" >&2; exit 1; }
ok() { printf 'ok   %s\n' "$*"; }

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for job in checks checks-eval gate-tests cheat-shard plugins accept run-project; do
  awk -v target="$job:" '
    /^  [a-z0-9-]+:$/ { inside = ($1 == target) }
    inside { print }
  ' "$wf" >"$work/$job"
done

[ ! -e "$old" ] || fail "cheat-partition.sh is still in the tree"
ok "the shell partition script is gone"

grep -q 'shard: \[0, 1, 2\]' "$work/cheat-shard" || fail "workflow matrix is not 0, 1, 2"
grep -q -- '--shard "${{ matrix.shard }}/3"' "$work/cheat-shard" || fail "a shard does not call mitos-gate cheats --shard"
grep -q 'mapfile' "$work/cheat-shard" && fail "the shard step still builds a bash name array"
grep -q 'cheat-partition.sh' "$wf" && fail "ci.yml still calls cheat-partition.sh"
grep -q 'status=$?' "$work/cheat-shard" || fail "the shard step does not keep the exit status"
grep -q 'shard-cases is empty' "$work/cheat-shard" || fail "an empty shard-cases file would not fail the shard"
grep -q 'cat .lake/cheats/table.txt' "$work/cheat-shard" || fail "a red shard does not print its table"
grep -q 'mitos-gate-bin' "$wf" || fail "prove is not given the checks binary"
grep -qF '/\.elan/' "$wf" || fail "the ldd guard does not refuse a toolchain library"
ok "workflow shard, binary upload and empty-record check are present"

co=$(grep -cE 'uses: actions/checkout@(v4|11d5960a326750d5838078e36cf38b85af677262 # v4\.4\.0)$' "$wf")
pc=$(grep -c 'persist-credentials: false' "$wf")
if [ "$co" != 9 ] || [ "$pc" != 9 ]; then
  fail "checkout=$co persist-credentials=$pc, want 9 and 9"
fi
grep -q '^concurrency:' "$wf" && fail "ci.yml has a top-level concurrency group"
ok "checkouts and the absent top-level concurrency group match"


awk '
  /^  [a-z0-9-]+:$/ { job = $1; gsub(":", "", job) }
  /^    timeout-minutes:/ { print job, $2 }
' "$wf" >"$work/timeouts"
expect=$'cancel-superseded 5\nchecks 30\nchecks-eval 30\ngate-tests 20\ncheat-shard 30\nplugins 5\naccept 20\nrun-project 20\nprove 10\ngate 45\nscorecard-comment 5'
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
awk '
  /^  prove:$/ { p = 1; next }
  /^  [a-z0-9-]+:$/ { p = 0 }
  p { print }
' "$wf" >"$work/prove"
[ "$(grep '^    needs:' "$work/prove")" = '    needs: [checks, checks-eval, gate-tests, cheat-shard, accept, run-project]' ] \
  || fail "prove must need checks, checks-eval, gate-tests, cheat-shard, accept and run-project"
grep -qFx '      always() &&' "$work/prove" \
  || fail "prove does not run after a failed, cancelled or skipped dependency"
grep -qFx '          CHECKS: ${{ needs.checks.result }}' "$work/prove" \
  || fail "prove does not pass the checks result"
grep -qFx '          CHECKS_EVAL: ${{ needs.checks-eval.result }}' "$work/prove" \
  || fail "prove does not pass the checks-eval result"
while IFS= read -r line; do
  grep -qFx "$line" "$work/prove" || fail "prove is missing: $line"
done <<'EOF'
          ACCEPT: ${{ needs.accept.result }}
          RUN_PROJECT: ${{ needs.run-project.result }}
          [ "$ACCEPT" = success ] || { echo "::error::accept ended $ACCEPT"; exit 1; }
          [ "$RUN_PROJECT" = success ] || { echo "::error::run-project ended $RUN_PROJECT"; exit 1; }
EOF
grep -qFx '          SHARDS: ${{ needs.cheat-shard.result }}' "$work/prove" \
  || fail "prove does not pass the cheat-shard result"
grep -qF -- '--checks "$CHECKS" --shards "$SHARDS" --merged merged' "$work/prove" \
  || fail "prove does not give both job results to the aggregate"
grep -qFx '          GATE_TESTS: ${{ needs.gate-tests.result }}' "$work/prove" \
  || fail "prove does not pass the gate-tests result"
grep -qFx '      - name: Verify gate test shards (mitos-gate suites verify)' "$work/prove" \
  || fail "prove does not have the named suites verify step"
grep -qFx '          chmod +x gate-bin/mitos-gate' "$work/prove" \
  || fail "prove does not mark gate-bin/mitos-gate executable"
grep -qFx '          gate-bin/mitos-gate suites verify '"\\" "$work/prove" \
  || fail "prove does not validate the gate-tests records with mitos-gate suites verify"
grep -qFx '            --job "checks-eval=${CHECKS_EVAL:-}" '"\\" "$work/prove" \
  || fail "prove does not pass checks-eval status to mitos-gate suites verify"
grep -qFx '            --job "gate-tests=${GATE_TESTS:-}" '"\\" "$work/prove" \
  || fail "prove does not pass gate-tests status to mitos-gate suites verify"
grep -qFx '            --shards 3 '"\\" "$work/prove" \
  || fail "prove does not pass --shards 3 to mitos-gate suites verify"
grep -qFx '            gate-test-logs/gate-tests-0 gate-test-logs/gate-tests-1 gate-test-logs/gate-tests-2' "$work/prove" \
  || fail "prove does not validate all three gate-tests artifacts"
grep -qFx '          pattern: gate-tests-*' "$work/prove" \
  || fail "prove does not download the gate-tests artifacts"
grep -q 'gate-tests.py verify' "$wf" \
  && fail "ci.yml still calls gate-tests.py verify"
[ "$(grep -c 'gate-bin/mitos-gate suites verify' "$work/prove")" = 1 ] \
  || fail "prove must verify gate-tests exactly once"
[ "$(grep -n 'chmod +x gate-bin/mitos-gate' "$work/prove" | cut -d: -f1)" -lt \
  "$(grep -n 'gate-bin/mitos-gate suites verify' "$work/prove" | cut -d: -f1)" ] \
  || fail "prove marks mitos-gate executable after suites verify"
[ "$(grep -n 'gate-bin/mitos-gate suites verify' "$work/prove" | cut -d: -f1)" -lt \
  "$(grep -n 'gate-bin/mitos-gate cheats aggregate' "$work/prove" | cut -d: -f1)" ] \
  || fail "prove validates gate-tests after aggregation"
grep -Eq '^      (- |  )(if|continue-on-error):' "$work/prove" \
  && fail "a prove step is conditional or hides a failure"
awk '
  /^      - name: Verify gate test shards \(mitos-gate suites verify\)$/ { inside = 1; next }
  inside && /^      - / { exit }
  inside { print }
' "$work/prove" >"$work/prove-verify"
grep -qFx '          set -euo pipefail' "$work/prove-verify" \
  || fail "prove suites verify step does not set -euo pipefail"
ok "prove needs all jobs and validates shell evidence before native aggregation"
grep -q 'name: cheat-logs' "$work/prove" || fail "prove does not upload cheat-logs"
grep -q 'if: always()' "$work/prove" && fail "prove uploads cheat-logs on a failed corpus"
grep -q 'Cheat corpus is rejected (mitos-gate cheats, runs in parallel)' "$work/prove" \
  || fail "the corpus step is not in prove"
grep -q 'cheat-partition.sh' "$work/prove" && fail "prove still runs the shell script"
grep -Eq 'lake |elan |LD_LIBRARY_PATH|\bldd\b' "$work/prove" && fail "prove builds or packs Lean"
grep -q 'gate-bin/mitos-gate cheats aggregate' "$work/prove" || fail "prove does not run the aggregate"
ok "gate cannot be skipped, and prove runs the uploaded binary"

awk '
  /^  cheat-shard:$/ { s = 1; next }
  /^  [a-z0-9-]+:$/ { s = 0 }
  s { print }
' "$wf" >"$work/shard"
grep -q 'if: always()' "$work/shard" || fail "a shard upload does not keep if: always()"
grep -q 'Cheat corpus is rejected' "$work/shard" && fail "a shard step is named like the corpus step"
ok "shard logs upload on a red run and no shard step wears the corpus name"

grep -qFx '        shard: [0, 1, 2]' "$work/gate-tests" || fail "gate-tests matrix changed"
grep -qFx '      fail-fast: false' "$work/gate-tests" || fail "gate-tests stops other workers"
grep -qFx '          fetch-depth: 0' "$work/gate-tests" || fail "gate-tests lost full history"
grep -qFx '      contents: read' "$work/gate-tests" || fail "gate-tests lost contents read"
grep -qFx '        run: lake build' "$work/gate-tests" || fail "gate-tests does not build"
awk '
  /^      - name: Gate suite shard / { inside = 1; next }
  inside && /^      - / { exit }
  inside && NF { print }
' "$work/gate-tests" >"$work/executor"
[ "$(cat "$work/executor")" = '        run: python3 -I .github/scripts/gate-tests.py run --shard "${{ matrix.shard }}/3" --out "$RUNNER_TEMP/gate-tests-${{ matrix.shard }}"' ] \
  || fail "gate-tests executor changed or can skip"
grep -qFx '          name: gate-tests-${{ matrix.shard }}' "$work/gate-tests" \
  || fail "gate-tests artifact identity changed"
grep -qFx '          path: ${{ runner.temp }}/gate-tests-${{ matrix.shard }}' "$work/gate-tests" \
  || fail "gate-tests output can enter the cache"
grep -qFx '        if: always()' "$work/gate-tests" || fail "gate-tests drops failed logs"
grep -qFx '          if-no-files-found: error' "$work/gate-tests" || fail "gate-tests accepts missing logs"
grep -qFx '          retention-days: 7' "$work/gate-tests" || fail "gate-tests lost short retention-days"
[ "$(grep -c 'gate-tests.test.py' "$work/checks")" = 1 ] \
  || fail "checks does not test the gate-tests protocol exactly once"
grep -q 'for t in gate/\*-test.sh' "$work/checks" && fail "checks still runs the serial suite loop"
grep -q 'continue-on-error:' "$work/gate-tests" && fail "gate-tests hides a failure"
for job in checks checks-eval gate-tests cheat-shard plugins; do
  sed -n '/^    if: >-$/,/^    runs-on:/p' "$work/$job" >"$work/$job-condition"
done
cmp -s "$work/checks-condition" "$work/checks-eval-condition" || fail "checks-eval event rule differs"
cmp -s "$work/checks-condition" "$work/gate-tests-condition" || fail "gate-tests event rule differs"
cmp -s "$work/checks-condition" "$work/cheat-shard-condition" || fail "cheat-shard event rule differs"
cmp -s "$work/checks-condition" "$work/plugins-condition" || fail "plugins event rule differs"
for job in accept run-project; do
  [ "$(grep -E '^    (needs|if):' "$work/$job")" = '    needs: plugins' ] \
    || fail "$job must depend on plugins without a separate condition"
  grep -qFx '          save: "false"' "$work/$job" || fail "$job must only restore the Lean cache"
done
grep -qFx "        plugin: \${{ fromJSON(needs.plugins.outputs.names) }}" "$work/accept" \
  || fail "accept must fan out from the discovered records"
grep -qFx '      fail-fast: false' "$work/accept" || fail "accept must run each leg to completion"
grep -qFx "          names=\$(.github/scripts/accept-plugins.sh --list)" "$work/plugins" \
  || fail "plugins must stop when --list fails"
ok "gate-tests isolated execution, artifacts and event rules are pinned"

grep -q 'would be empty, and mitos-gate cheats with no names runs the whole corpus' \
  "$root/gate/MitosGate/CheatsShard.lean" || fail "the empty-shard refusal is not in Lean"
ok "the empty-shard refusal is the Lean sentence"

echo "cheat-shard: done"
