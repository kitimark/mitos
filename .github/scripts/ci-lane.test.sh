#!/usr/bin/env bash
# With an argument (a copy of the repository root) it checks that copy; with none it checks this
# repository and then that each mutation below fails.
set -euo pipefail
here=$(cd "$(dirname "$0")/../.." && pwd)
fail() { printf 'FAIL %s\n' "$*" >&2; exit 1; }

listed='rules build core eval_lane gate_tests lean_tests cheat_shard accept'
helpers='runlog diff_runner mutants_prepare scorecard cheat_run'

inventory=$(cat <<'LIST'
rules|python3 .agents/scripts/agents-skills.py check
rules|.claude/scripts/gh-api-rest.test.sh
rules|.claude/scripts/sourced-bash.test.sh
rules|.claude/scripts/plan-tasks.test.sh
rules|.claude/scripts/pre-pr-check.test.sh
rules|.github/scripts/vendor-provenance.test.sh
rules|.github/scripts/vendor-provenance.sh --if-changed
rules|.github/scripts/cancel-superseded.test.sh
rules|.github/scripts/cache-key.test.sh
rules|.github/scripts/bump-lean.test.sh
rules|.github/scripts/cheat-shard.test.sh
rules|.github/scripts/ci-lane.test.sh
rules|.github/scripts/ci-trust.test.sh
rules|.github/scripts/no-tracked-lake.sh
rules|.github/scripts/no-tracked-lake.test.sh
build|lake build --wfail "${targets[@]}"
build|standalone_gate
build|pack_tree
core|.github/scripts/land-retirement.test.sh
core|.github/scripts/app-token.test.sh
core|.github/scripts/accept-plugins.test.sh
core|.github/scripts/nightly-baseline.test.sh
core|python3 -I .github/scripts/gate-tests.test.py
core|runlog
core|lake exe mitos-gate imports
core|lake exe mitos-gate lock --check
core|bash -c 'cd core && lake check'
core|bash -c 'cd core && lake comparator --paranoid'
core|.github/scripts/run-boundary.test.sh
core|.github/scripts/run-boundary.sh
eval_lane|.github/scripts/accept-plugins.sh --lint-only
eval_lane|bash -c 'cd examples/acme && lake build --wfail'
eval_lane|diff_runner
eval_lane|mutants_prepare
eval_lane|scorecard
gate_tests|python3 -I .github/scripts/gate-tests.py run --shard "$1/$gate_test_shards" --out "$out"
lean_tests|lake test -- --jobs 4 --shard "$1/$lean_test_shards" --record-dir "$out"
lean_tests|lake --dir run test -- --record-dir "$RUNNER_TEMP/run-out"
cheat_shard|cheat_run "$1"
accept|.github/scripts/accept-plugins.sh --lint-only
accept|.github/scripts/accept-plugins.sh --record
LIST
)

glue_pinned=$(cat <<'GLUE'
#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
targets=(mitos-gate mitos-test +MitosGate.Land.Fifo.Fixtures)
gate_test_shards=3
lean_test_shards=1
cheat_shards=3
lanes() { printf '%s\n' core eval gate-tests-{0..2} lean-tests-0 cheat-shard-{0..2} accept; }
step() { printf '::group::%s\n' "$1"; shift; ( "$@" ); printf '::endgroup::\n'; }
need_shellcheck() { command -v shellcheck >/dev/null 2>&1 || { sudo apt-get update -q && sudo apt-get install -y -q shellcheck; }; }
standalone_gate() {
  ldd .lake/build/bin/mitos-gate | tee "$RUNNER_TEMP/mitos-gate.ldd"
  if grep -E 'not found|/\.elan/' "$RUNNER_TEMP/mitos-gate.ldd"; then
    echo "::error::mitos-gate needs a Lean shared library; prove runs it without a toolchain"
    return 1
  fi
}
pack_tree() {
  tar -I 'zstd -T0 -3' -cf "$RUNNER_TEMP/lake-tree.tar.zst" \
    --exclude=.lake/cheats --exclude=.lake/mutants .lake core/.lake
  ls -l "$RUNNER_TEMP/lake-tree.tar.zst"
}
handover_is_complete() { lake build --no-build "${targets[@]}"; }
usage() { echo "usage: ci-lane.sh rules | build | --lanes | <lane>" >&2; exit 2; }
lane=${1:-}
[ $# -eq 1 ] || usage
case $lane in
  --lanes) lanes ;;
  rules) rules ;;
  build) build ;;
  *)
    lanes | grep -qxF -- "$lane" || usage
    out=${RUNNER_TEMP:?}/out
    step "The handed-over tree is complete, so this lane compiles none of it" handover_is_complete
    case $lane in
      core) core ;;
      eval) eval_lane ;;
      gate-tests-*) gate_tests "${lane#gate-tests-}" ;;
      lean-tests-*) lean_tests "${lane#lean-tests-}" ;;
      cheat-shard-*) cheat_shard "${lane#cheat-shard-}" ;;
      accept) accept ;;
      *) usage ;;
    esac ;;
esac
GLUE
)

check() {
  local root=$1 lane wf want got yaml fn defs flat
  lane=$root/.github/scripts/ci-lane.sh wf=$root/.github/workflows/ci.yml
  body() { awk -v f="$1() {" '$0 == f { in_ = 1; next } in_ && /^}/ { exit } in_ { print }' "$lane"; }
  steps() { body "$1" | sed -n 's/^  step "[^"]*" //p'; }
  job() { awk -v t="  $1:" '/^  [a-z0-9-]+:$/ { in_ = ($0 == t) } in_' "$wf"; }
  glue() { awk -v free="$listed $helpers" '
      BEGIN { n = split(free, f, " "); for (i = 1; i <= n; i++) skip[f[i] "() {"] = 1 }
      NR == 1 { print; next }
      inbody { if ($0 == "}") inbody = 0; next }
      $0 in skip { inbody = 1; next }
      /^[[:space:]]*(#.*)?$/ { next }
      { print }' "$lane"; }

  [ "$(glue)" = "$glue_pinned" ] \
    || fail "the glue of ci-lane.sh, which decides whether any step runs, changed: $(diff <(printf '%s\n' "$glue_pinned") <(glue) | grep -m 2 '^[<>]' | tr '\n' ' ')"
  defs=$(sed -nE 's/^[[:space:]]*([A-Za-z_][A-Za-z0-9_]*)[[:space:]]*\(\).*/\1/p' "$lane" | sort)
  [ -z "$(uniq -d <<<"$defs")" ] || fail "ci-lane.sh defines $(uniq -d <<<"$defs" | head -1) twice, and bash runs the later one"

  want='core eval gate-tests-0 gate-tests-1 gate-tests-2 lean-tests-0 cheat-shard-0 cheat-shard-1 cheat-shard-2 accept'
  got=$(bash "$lane" --lanes | tr '\n' ' ')
  [ "${got% }" = "$want" ] || fail "ci-lane.sh --lanes is [${got% }], pinned [$want]"
  yaml=$(job lane | sed -n 's/^        lane: \[\(.*\)\]$/\1/p' | tr -d ',')
  [ "$yaml" = "$want" ] || fail "ci.yml's lane matrix is [$yaml], ci-lane.sh has [$want]"
  job prove | grep -qF -- '--shards 3 \' || fail "prove does not verify 3 gate-test shards"
  job prove | grep -qFx '            gate-test-logs/gate-tests-0 gate-test-logs/gate-tests-1 gate-test-logs/gate-tests-2' \
    || fail "prove does not read every gate-tests lane"
  job prove | grep -qFx '            shards/cheat-shard-0 shards/cheat-shard-1 shards/cheat-shard-2' \
    || fail "prove does not read every cheat-shard lane"
  job prove | grep -qF -- '--shards 1 \' || fail "prove does not verify 1 lean-tests shard"
  job prove | grep -qFx '            lean-test-logs/lean-tests-0' || fail "prove does not read every lean-tests lane"
  job prove | grep -qFx '            run-test-logs/run-tests-0' || fail "prove does not read the run/ record"

  [ "$(job rules | grep -cE '^(      - |        )run: ')" = 1 ] && job rules | grep -qFx '        run: .github/scripts/ci-lane.sh rules' \
    || fail "the rules job does not run exactly ci-lane.sh rules"
  [ "$(job build | grep -cE '^(      - |        )run: ')" = 1 ] && job build | grep -qFx '        run: .github/scripts/ci-lane.sh build' \
    || fail "the build job does not run exactly ci-lane.sh build"
  [ "$(job lane | grep -cE '^(      - |        )run: ')" = 1 ] && job lane | grep -qFx '        run: .github/scripts/ci-lane.sh "$LANE"' \
    || fail "the lane job does not run exactly ci-lane.sh \"\$LANE\""

  flat="^  step \"[^\"]*\" ([^|;&']|'[^']*')+\$|^  need_shellcheck\$|^  # |^\$"
  for fn in $listed; do
    if body "$fn" | grep -vE "$flat" | grep -q .; then
      fail "$fn is not a flat list of steps: $(body "$fn" | grep -vE "$flat" | head -1)"
    fi
  done
  [ "$(steps build | tr '\n' '|')" = 'lake build --wfail "${targets[@]}"|standalone_gate|pack_tree|' ] \
    || fail "build runs more than the gate build, the ldd check and the pack, so code an agent can merge could run before the tree is packed"
  for fn in $listed; do
    [ "$(steps "$fn")" = "$(sed -n "s/^$fn|//p" <<<"$inventory")" ] \
      || fail "$fn does not run exactly the inventory's steps, in order: $(diff <(sed -n "s/^$fn|//p" <<<"$inventory") <(steps "$fn") | grep -m 2 '^[<>]' | tr '\n' ' ')"
  done
  [ "$(steps core | tail -2 | tr '\n' '|')" = '.github/scripts/run-boundary.test.sh|.github/scripts/run-boundary.sh|' ] \
    || fail "run/ does not go last in core, so a later step could run with examples/ moved aside"
  [ "$(steps eval_lane | head -1)" = '.github/scripts/accept-plugins.sh --lint-only' ] \
    || fail "the eval lane builds a judged workspace before gate 1"
  [ "$(steps accept | tr '\n' '|')" = '.github/scripts/accept-plugins.sh --lint-only|.github/scripts/accept-plugins.sh --record|' ] \
    || fail "accept does not lint every record before it accepts them"
  body rules | grep -qE '(^|[^A-Za-z0-9_./-])lake( |$)' && fail "rules runs Lake, so a red build would hide it"

  if sed 1d "$lane" | grep -nE '\|\| *(true|:)|\|\| *exit 0|set \+o|set \+[a-z]*e|continue-on-error|trap |LAKE_|GITHUB_ENV|^[[:space:]]*(unset|export|declare -x) |--unset|(^|[^[:alnum:]_./-])(env|exec)([^[:alnum:]_-]|$)' >&2 ||
    grep -nE '(^|[^[:alnum:]_-])sudo( |$)' "$lane" | grep -vE '^[0-9]+:need_shellcheck\(\) \{' >&2; then
    fail "ci-lane.sh can swallow a failure or change the environment of Lake"
  fi
  return 0
}

if [ $# -eq 1 ]; then check "$1"; exit; fi
check "$here"
printf 'ok   the lanes, the inventory, the glue and the step shape hold\n'

scratch=$(mktemp -d); trap 'rm -rf "$scratch"' EXIT
mutate() {  # name file old new
  local copy=$scratch/$1
  mkdir -p "$copy" && cp -r "$here/.github" "$copy/"
  python3 -I -c 'import sys,pathlib; p=pathlib.Path(sys.argv[1]); s=p.read_text(); assert sys.argv[2] in s, sys.argv[2]; p.write_text(s.replace(sys.argv[2], sys.argv[3], 1))' \
    "$copy/$2" "$3" "$4"
  if (check "$copy") >/dev/null 2>&1; then fail "mutation $1 passed"; fi
  printf 'ok   refuses %s\n' "$1"
}
sh=.github/scripts/ci-lane.sh wf=.github/workflows/ci.yml
suite='  step "Every app token is narrowed in trusted" .github/scripts/app-token.test.sh'
mutate suite-dropped "$sh" "$suite"$'\n' ''
mutate suite-swallowed "$sh" "$suite" "$suite || true"
mutate suite-conditional "$sh" "$suite" "  if false; then"$'\n'"$suite"$'\n'"  fi"
mutate suite-twice "$sh" "$suite" "$suite"$'\n'"$suite"
mutate suite-or-else "$sh" "$suite" "$suite || echo skipped"
mutate comparator-not-paranoid "$sh" "lake comparator --paranoid'" "lake comparator'"
mutate set-plus-e "$sh" 'cd "$(dirname "$0")/../.."' $'set +e\ncd "$(dirname "$0")/../.."'
mutate set-o-errexit "$sh" $'cd "$(dirname "$0")/../.."\n' $'cd "$(dirname "$0")/../.."\nset +o errexit\n'
mutate lake-cache-on "$sh" 'cd "$(dirname "$0")/../.."' $'export LAKE_NO_CACHE=0\ncd "$(dirname "$0")/../.."'
mutate env-i-in-scorecard "$sh" $'  lake --dir eval/score build\n' $'  env -i HOME="$HOME" PATH="$PATH" lake --dir eval/score build\n'
mutate sudo-lake-in-scorecard "$sh" $'  lake --dir eval/score build\n' $'  sudo lake --dir eval/score build\n'
mutate empty-env-in-mutants "$sh" 'sys.argv[1]])' 'sys.argv[1]], env={})'
mutate handover-after-lane "$sh" $'    step "The handed-over tree is complete, so this lane compiles none of it" handover_is_complete\n    case $lane in\n' \
  $'    case $lane in\n'
mutate handover-fewer-targets "$sh" 'lake build --no-build "${targets[@]}";' 'lake build --no-build;'
mutate build-warnings-pass "$sh" 'lake build --wfail "${targets[@]}"' 'lake build "${targets[@]}"'
mutate build-wfail-lowered "$sh" 'lake build --wfail "${targets[@]}"' 'lake build --fail-level=error "${targets[@]}"'
mutate acme-warnings-pass "$sh" "cd examples/acme && lake build --wfail'" "cd examples/acme && lake build'"
mutate impl-in-build "$sh" '  step "The gate binary does not need the toolchain at runtime" standalone_gate' \
  $'  step "Build core\'s implementation and proofs" bash -c \'cd core && lake build\'\n  step "The gate binary does not need the toolchain at runtime" standalone_gate'
mutate lint-after-build "$sh" \
  $'  step "Judged files pass gate 1 before any build" .github/scripts/accept-plugins.sh --lint-only\n  step "Example workspace builds" bash -c \'cd examples/acme && lake build --wfail\'' \
  $'  step "Example workspace builds" bash -c \'cd examples/acme && lake build --wfail\'\n  step "Judged files pass gate 1 before any build" .github/scripts/accept-plugins.sh --lint-only'
mutate lane-missing-from-script "$sh" 'cheat-shard-{0..2} accept;' 'cheat-shard-{0..2};'
mutate lane-missing-from-matrix "$wf" ', accept]' ']'
mutate fewer-shards "$sh" 'cheat_shards=3' 'cheat_shards=2'
mutate lean-tests-missing-from-script "$sh" 'gate-tests-{0..2} lean-tests-0 ' 'gate-tests-{0..2} '
mutate lean-tests-missing-from-matrix "$wf" 'gate-tests-2, lean-tests-0, ' 'gate-tests-2, '
mutate lean-tests-not-verified "$wf" '            lean-test-logs/lean-tests-0' '            lean-test-logs/lean-tests-x'
mutate lean-tests-no-record "$sh" ' --record-dir "$out"' ''
mutate lean-tests-swallowed "$sh" '--record-dir "$out"' '--record-dir "$out" || true'
mutate lean-tests-dispatch-noop "$sh" '      lean-tests-*) lean_tests "${lane#lean-tests-}" ;;' '      lean-tests-*) : ;;'
mutate run-tests-not-verified "$wf" '            run-test-logs/run-tests-0' '            run-test-logs/run-tests-x'
mutate run-tests-no-record "$sh" ' --record-dir "$RUNNER_TEMP/run-out"' ''
mutate test-driver-not-built "$sh" 'mitos-gate mitos-test +MitosGate' 'mitos-gate +MitosGate'
mutate rules-builds "$sh" '  step "No tracked file lies under a .lake directory"' $'  step "Build" lake build\n  step "No tracked file lies under a .lake directory"'
mutate run-not-last "$sh" '  step "The runner boundary script refuses what it must" .github/scripts/run-boundary.test.sh' \
  $'  step "Run log again" runlog\n  step "The runner boundary script refuses what it must" .github/scripts/run-boundary.test.sh'
mutate logs-packed "$sh" '--exclude=.lake/cheats --exclude=.lake/mutants ' ''
mutate lane-runs-own-command "$wf" '        run: .github/scripts/ci-lane.sh "$LANE"' $'        run: .github/scripts/ci-lane.sh "$LANE"\n      - run: lake build'
mutate dispatch-core-noop "$sh" '      core) core ;;' '      core) : ;;'
mutate dispatch-rules-noop "$sh" '  rules) rules ;;' '  rules) : ;;'
mutate dispatch-build-noop "$sh" '  build) build ;;' '  build) : ;;'
mutate step-nop "$sh" 'shift; ( "$@" ); printf' 'shift; printf'
mutate step-echo-swallow "$sh" '( "$@" );' '( "$@" ) || echo failed;'
mutate core-redefined "$sh" $'\n# --- dispatch' $'\ncore() {\n  :\n}\n\n# --- dispatch'
mutate scorecard-dead-copy "$sh" $'scorecard() {\n' $'scorecard() {\n  :\n}\n\nscorecard_kept() {\n'
