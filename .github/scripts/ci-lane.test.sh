#!/usr/bin/env bash
# With an argument (a copy of the repository root) it checks that copy; with none it checks this
# repository and then that each mutation below fails.
set -euo pipefail
here=$(cd "$(dirname "$0")/../.." && pwd)
fail() { printf 'FAIL %s\n' "$*" >&2; exit 1; }

listed='rules build core kernel eval_lane eval_mutants gate_tests lean_tests run_tests cheat_shard accept accept_pr prove'
helpers='classify select_lanes project selected_lanes cheat_run'

inventory=$(cat <<'LIST'
rules|python3 .agents/scripts/agents-skills.py check
rules|python3 -I .github/scripts/doc-links.py
rules|python3 -I .github/scripts/doc-links.test.py
rules|.github/scripts/vendor-provenance.test.sh
rules|.github/scripts/vendor-provenance.sh --if-changed
rules|.claude/scripts/pstack.test.sh
rules|.claude/scripts/check-pstack.sh --if-changed
rules|.github/scripts/agent-tests.sh
rules|.github/scripts/agent-tests.test.sh
rules|.github/scripts/cancel-superseded.test.sh
rules|.github/scripts/bump-lean.test.sh
rules|.github/scripts/background.test.sh
rules|.github/scripts/ci-select.test.sh
rules|.github/scripts/ci-lane.test.sh
rules|.github/scripts/no-tracked-lake.sh
rules|.github/scripts/no-tracked-lake.test.sh
rules|.github/scripts/run-shellcheck.sh
rules|.github/scripts/actionlint.sh
build|project build
build|lake build --wfail "${targets[@]}"
build|standalone_gate
build|pack_tree
core|.github/scripts/app-token.test.sh
core|.github/scripts/nightly-baseline.test.sh
core|.github/scripts/unit-ledger.test.sh
core|.github/scripts/ci-on-main.test.sh
core|python3 -I .github/scripts/prove.test.py
core|lake exe mitos-gate imports
core|lake exe mitos-gate manifests
core|.github/scripts/bump-lean.test.sh --planner --if-changed
core|lake --dir core build --wfail
core|in_unit check/core-contract .lake/build/bin/mitos-gate core --paranoid
core|in_unit check/run-boundary .github/scripts/run-boundary.sh
kernel|lake --dir core build --wfail
kernel|in_unit check/kernel bash -c 'cd core && lake check'
eval_lane|lake exe mitos-gate accept --all --lint-only
eval_lane|lake exe mitos-gate sandbox build --workspace examples/acme
eval_lane|lake --dir eval/score build --no-build acme/Models acme/Plugins
eval_lane|diff_runner
eval_lane|oracle_test
eval_lane|scorecard
eval_lane|lean_imports
eval_mutants|lake exe mitos-gate accept --all --lint-only
eval_mutants|mkdir -p "$out"
eval_mutants|lake --dir eval/mutants test --wfail -- --jobs 2 --record-dir "$out/mutants"
gate_tests|/usr/bin/time -v .lake/build/bin/mitos-test --native --shard "$1/$gate_test_shards" --record-dir "$out"
lean_tests|lake test -- --jobs 4 --shard "$1/$lean_test_shards" --record-dir "$out"
run_tests|lake --dir run test -- --record-dir "$out"
cheat_shard|cheat_run "$1"
accept|lake exe mitos-gate accept --all --lint-only
accept|lake exe mitos-gate accept --all --judge
accept_pr|/usr/bin/time -v .lake/build/bin/mitos-gate accept-ci run --shard "$1/$accept_shards" --jobs "$accept_jobs" "$out"
prove|jobs_succeeded
prove|unpack_gate
prove|verify_selected
prove|gate-bin/mitos-gate units check .
LIST
)

glue_pinned=$(cat <<'GLUE'
#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
targets=(mitos-gate mitos-test MitosGateSuites BenchSuites PRSuites)
gate_test_shards=1
lean_test_shards=4
cheat_shards=3
accept_shards=N
accept_jobs=N
[[ $accept_shards =~ ^[1-9][0-9]{0,2}$ && $accept_shards -le 256 && $accept_jobs =~ ^[1-9][0-9]*$ ]] || exit 2
lanes() { printf '%s\n' core kernel eval eval-1 gate-tests-0 lean-tests-{0..3} run-tests-0 cheat-shard-{0..2} "$@"; }
pr_lanes() {
  local i
  lanes
  for ((i = 0; i < accept_shards; i++)); do printf 'accept-%s\n' "$i"; done
}
event_lanes() {
  if [ "${GITHUB_EVENT_NAME:-}" = pull_request ]; then pr_lanes; else lanes accept; fi
}
in_unit() { .lake/build/bin/mitos-gate units run "$@"; }
step() { printf '::group::%s\n' "$1"; shift; ( "$@" ); printf '::endgroup::\n'; }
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
  if [ -f "$RUNNER_TEMP/selected-lanes.json" ] && jq -e 'index("run-tests-0") != null' "$RUNNER_TEMP/selected-lanes.json" >/dev/null; then
    .github/scripts/runner-inputs.sh pack
  fi
}
handover_is_complete() { lake build --no-build "${targets[@]}"; }
selector=gate/MitosGate/Workflow/CiSelect.lean
jobs_succeeded() {
  local sel
  [ "$RULES" = success ] || { echo "::error::rules ended $RULES"; return 1; }
  [ "$BUILD" = success ] || { echo "::error::build ended $BUILD"; return 1; }
  sel=$(selected_lanes <<< "${SELECTED?}") || { echo "::error::the selection is not one JSON list of lane names"; return 1; }
  if jq -e 'length == 0' <<< "$sel" > /dev/null; then
    [ "$LANES" = skipped ] || { echo "::error::no lane is selected, and the lane job ended $LANES"; return 1; }
  else
    [ "$LANES" = success ] || { echo "::error::a lane ended $LANES"; return 1; }
  fi
}
unpack_gate() {
  mkdir -p gate-bin
  tar -I zstd -xf "$RUNNER_TEMP/lake-tree.tar.zst" -C gate-bin --strip-components=3 .lake/build/bin/mitos-gate
  chmod +x gate-bin/mitos-gate
}
shard_dirs() {
  local i
  for ((i = 0; i < $3; i++)); do
    printf '%s\n' "$1/$2-$i"
  done
}
verify_selected() {
  local fams dirs
  local -a jobs=("$RULES" "$BUILD" "$LANES" "$SELECTED" --accept-shards "$accept_shards") verified=()
  fams=$(gate-bin/mitos-gate workflow evidence plan "${jobs[@]}")
  if grep -qxF gate-tests <<< "$fams"; then
    mapfile -t dirs < <(shard_dirs gate-test-logs gate-tests "$gate_test_shards")
    gate-bin/mitos-gate suites verify --native --job "lane=$LANES" --shards "$gate_test_shards" "${dirs[@]}"
    verified+=(gate-tests)
  fi
  if grep -qxF lean-tests <<< "$fams"; then
    mapfile -t dirs < <(shard_dirs lean-test-logs lean-tests "$lean_test_shards")
    gate-bin/mitos-gate suites verify --prefix lean-tests --job "lane=$LANES" --shards "$lean_test_shards" "${dirs[@]}"
    verified+=(lean-tests)
  fi
  if grep -qxF run-tests <<< "$fams"; then
    gate-bin/mitos-gate suites verify --prefix run-tests --job "lane=$LANES" --shards 1 run-test-logs/run-tests-0
    verified+=(run-tests)
  fi
  if grep -qxF cheat-shard <<< "$fams"; then
    mapfile -t dirs < <(shard_dirs shards cheat-shard "$cheat_shards")
    gate-bin/mitos-gate cheats aggregate --checks "$BUILD" --shards "$LANES" --merged merged "${dirs[@]}"
    [ -n "$(ls -A merged 2>/dev/null)" ] || { echo "::error::the cheat aggregate wrote no merged logs"; return 1; }
    verified+=(cheat-shard)
  fi
  if grep -qxF accept <<< "$fams"; then
    gate-bin/mitos-gate accept-ci verify --shards "$accept_shards" "$LANES" "$RUNNER_TEMP/accept-logs"
    verified+=(accept)
  fi
  gate-bin/mitos-gate workflow evidence confirm "${jobs[@]}" "${verified[@]}"
}
diff_runner() {
  in_unit check/oracles .github/scripts/oracles.sh diff
}
oracle_test() {
  in_unit check/oracles .github/scripts/oracles.sh oracle
}
lean_imports() {
  in_unit check/oracles .github/scripts/oracles.sh lean-imports
}
scorecard() {
  lake --dir eval/score build --wfail
  mkdir -p "$out"
  : > "$out/scorecard.md"
  for f in eval/fixtures/*/; do
    in_unit "${f%/}" eval/score/.lake/build/bin/mitos-score "${f%/}" >> "$out/scorecard.md"
    echo >> "$out/scorecard.md"
  done
  cat "$out/scorecard.md"
  cat "$out/scorecard.md" >> "${GITHUB_STEP_SUMMARY:-/dev/null}"
}
usage() { echo "usage: ci-lane.sh rules | select | build | prove | --lanes | --pr-lanes | <lane>" >&2; exit 2; }
lane=${1:-}
[ $# -eq 1 ] || usage
case $lane in
  --lanes) lanes accept ;;
  --pr-lanes) pr_lanes ;;
  rules) rules ;;
  select) select_lanes ;;
  build) build ;;
  prove) prove ;;
  *)
    grep -qxF -- "$lane" <<<"$(event_lanes)" || usage
    out=${RUNNER_TEMP:?}/out
    if [ "$lane" = run-tests-0 ]; then
      step "Check the runner inputs and absence of a source checkout" .github/scripts/runner-inputs.sh check
    elif [ "$lane" = kernel ]; then
      step "On a pull request, delete the files this lane does not read" project "$lane"
    else
      step "On a pull request, delete the files this lane does not read" project "$lane"
      step "The handed-over tree is complete, so this lane compiles none of it" handover_is_complete
    fi
    if [ "$lane" != run-tests-0 ]; then
      step "List the files that each CI unit declares" .lake/build/bin/mitos-gate units plan
    fi
    case $lane in
      core) core ;;
      kernel) kernel ;;
      eval) eval_lane ;;
      eval-1) eval_mutants ;;
      gate-tests-*) gate_tests "${lane#gate-tests-}" ;;
      lean-tests-*) lean_tests "${lane#lean-tests-}" ;;
      run-tests-0) MITOS_UNIT_COMMANDS=extract run_tests ;;
      cheat-shard-*) cheat_shard "${lane#cheat-shard-}" ;;
      accept) accept ;;
      accept-*) accept_pr "${lane#accept-}" ;;
      *) usage ;;
    esac ;;
esac
GLUE
)

# What the oracle steps run. The glue holds the calls.
oracles_pinned=$(cat <<'ORACLES'
#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
go_bin=${RUNNER_TEMP:?}/go-$(tr -d '[:space:]' < eval/diff/.go-version)/go/bin
case ${1:-} in
  diff)
    .github/scripts/install-go.sh
    eval/oracle/trace/fetch-pins.sh "$PWD/eval/oracle/testdata/upstream/GoMod"
    lake --dir eval/diff build --wfail
    lake --dir eval/diff exe mitos-diff pins eval/diff eval/oracle/testdata/upstream/GoMod
    PATH="$go_bin:$PATH" lake --dir eval/diff test --wfail
    ;;
  oracle)
    .github/scripts/install-go.sh
    PATH="$go_bin:$PATH" eval/oracle/test.sh
    ;;
  lean-imports)
    eval/oracle/trace/fetch-pins.sh "$PWD"/eval/oracle/{leanimport,leanimpact}/testdata/mitos
    lake --dir eval/score exe lean-imports compare eval/oracle/leanimport/testdata/{headers,workspace,mitos}
    lake --dir eval/score exe lean-imports admitted eval/oracle/leanimport/testdata/{headers,workspace,mitos}
    lake --dir eval/score exe lean-imports impact eval/oracle/leanimpact/testdata/{workspace,mitos}
    lake --dir eval/score exe lean-imports differential
    ;;
  *) echo "usage: oracles.sh diff | oracle | lean-imports" >&2; exit 2 ;;
esac
ORACLES
)

check() {
  local root=$1 lane wf want got yaml fn defs flat
  lane=$root/.github/scripts/ci-lane.sh wf=$root/.github/workflows/ci.yml
  body() { awk -v f="$1() {" '$0 == f { in_ = 1; next } in_ && /^}/ { exit } in_ { print }' "$lane"; }
  steps() { body "$1" | sed -n 's/^  step "[^"]*" //p'; }
  job() { awk -v t="  $1:" '/^  [a-z0-9-]+:$/ { in_ = ($0 == t) } in_' "$wf"; }
  glue() { awk -v free="$listed $helpers" '
      BEGIN { n = split(free, f, " "); for (i = 1; i <= n; i++) skip[f[i] "() {"] = 1 }
      /^accept_(shards|jobs)=[1-9][0-9]*$/ { sub(/=[0-9]+$/, "=N") }
      NR == 1 { print; next }
      inbody { if ($0 == "}") inbody = 0; next }
      $0 in skip { inbody = 1; next }
      /^[[:space:]]*(#.*)?$/ { next }
      { print }' "$lane"; }

  [ "$(glue)" = "$glue_pinned" ] \
    || fail "the glue of ci-lane.sh, which decides whether any step runs, changed: $(diff <(printf '%s\n' "$glue_pinned") <(glue) | grep -m 2 '^[<>]' | tr '\n' ' ')"
  got=$(awk 'NR == 1 || !/^[[:space:]]*(#.*)?$/' "$root/.github/scripts/oracles.sh")
  [ "$got" = "$oracles_pinned" ] \
    || fail "oracles.sh, the steps of the oracles, changed: $(diff <(printf '%s\n' "$oracles_pinned") <(printf '%s\n' "$got") | grep -m 2 '^[<>]' | tr '\n' ' ')"
  defs=$(sed -nE 's/^[[:space:]]*([A-Za-z_][A-Za-z0-9_]*)[[:space:]]*\(\).*/\1/p' "$lane" | sort)
  [ -z "$(uniq -d <<<"$defs")" ] || fail "ci-lane.sh defines $(uniq -d <<<"$defs" | head -1) twice, and bash runs the later one"

  want='core kernel eval eval-1 gate-tests-0 lean-tests-0 lean-tests-1 lean-tests-2 lean-tests-3 run-tests-0 cheat-shard-0 cheat-shard-1 cheat-shard-2 accept'
  got=$(bash "$lane" --lanes | tr '\n' ' ')
  [ "${got% }" = "$want" ] || fail "ci-lane.sh --lanes is [${got% }], pinned [$want]"
  [ "$(job lane | grep -cE '^        lane: ')" = 1 ] && job lane | grep -qFx '        lane: ${{ fromJSON(needs.build.outputs.lanes) }}' \
    || fail "ci.yml's lane matrix is not exactly the build job's selection, so a lane of ci-lane.sh --lanes could be left out for good"
  got=$(bash "$lane" --pr-lanes | tr '\n' ' ')
  local n expected
  n=$(sed -n 's/^accept_shards=//p' "$lane")
  expected=$(seq 0 "$((n - 1))" | sed 's/^/accept-/' | paste -sd ' ')
  [ "${got% }" = "${want% accept} $expected" ] || fail "wrong PR acceptance shards"
  job prove | grep -qFx '          path: ${{ runner.temp }}/accept-logs' &&
    job prove | grep -qFx '          pattern: accept-*' || fail "missing acceptance evidence"
  job prove | grep -qFx '          pattern: gate-tests-*' &&
    job prove | grep -qFx '          merge-multiple: false' || fail "missing or merged native artifacts"
  job build | grep -qFx '      attempt: ${{ github.run_attempt }}' || fail "lost build attempt"
  for j in lane prove; do
    job "$j" | grep -qFx '      MITOS_BUILD_ATTEMPT: ${{ needs.build.outputs.attempt }}' ||
      fail "$j does not use the identity of its build"
  done
  vs=$(body verify_selected)
  for pair in gate-tests:gate_test_shards lean-tests:lean_test_shards cheat-shard:cheat_shards; do
    fam=${pair%%:*} var=${pair##*:}
    [ "$(bash "$lane" --lanes | grep -cE "^$fam-[0-9]+\$")" = "$(sed -n "s/^$var=//p" "$lane")" ] \
      || fail "the number of $fam lanes is not $var, so prove verifies a different number of shards"
  done
  grep -qFx '    gate-bin/mitos-gate suites verify --native --job "lane=$LANES" --shards "$gate_test_shards" "${dirs[@]}"' <<<"$vs" \
    || fail "prove does not verify the gate-test shards with the lane result"
  grep -qFx '    mapfile -t dirs < <(shard_dirs gate-test-logs gate-tests "$gate_test_shards")' <<<"$vs" \
    || fail "prove does not read every gate-tests lane"
  grep -qFx '    mapfile -t dirs < <(shard_dirs shards cheat-shard "$cheat_shards")' <<<"$vs" \
    || fail "prove does not read every cheat-shard lane"
  grep -qFx '    gate-bin/mitos-gate suites verify --prefix lean-tests --job "lane=$LANES" --shards "$lean_test_shards" "${dirs[@]}"' <<<"$vs" \
    || fail "prove does not verify the lean-tests shards with the lane result"
  grep -qFx '    mapfile -t dirs < <(shard_dirs lean-test-logs lean-tests "$lean_test_shards")' <<<"$vs" \
    || fail "prove does not read every lean-tests lane"
  grep -qFx '    gate-bin/mitos-gate suites verify --prefix run-tests --job "lane=$LANES" --shards 1 run-test-logs/run-tests-0' <<<"$vs" \
    || fail "prove does not read the run/ record"
  for folder in gate-test-logs lean-test-logs run-test-logs shards; do
    job prove | grep -qFx "          path: $folder" || fail "prove's download step does not fill $folder, which verify_selected reads"
  done
  [ "$(job prove | grep -cE '^(      - |        )run: ')" = 1 ] && job prove | grep -qFx '        run: .github/scripts/ci-lane.sh prove' \
    || fail "the prove job does not run exactly ci-lane.sh prove"

  [ "$(job rules | grep -cE '^(      - |        )run: ')" = 1 ] && job rules | grep -qFx '        run: .github/scripts/ci-lane.sh rules' \
    || fail "the rules job does not run exactly ci-lane.sh rules"
  [ "$(job build | grep -cE '^(      - |        )run: ')" = 2 ] && job build | grep -qFx '        run: .github/scripts/ci-lane.sh build' \
    && job build | grep -qFx '        run: .github/scripts/ci-lane.sh select' \
    || fail "the build job does not run exactly ci-lane.sh select and ci-lane.sh build"
  [ "$(job build | grep -nFx '        run: .github/scripts/ci-lane.sh select' | cut -d: -f1)" -lt \
    "$(job build | grep -nFx '        run: .github/scripts/ci-lane.sh build' | cut -d: -f1)" ] \
    || fail "the build job selects the lanes after it builds"
  body prove | grep -q SELECTED && fail "prove sets its own selection, so the lanes that build selected are not the ones it verifies"
  [ "$(job lane | grep -cE '^(      - |        )run: ')" = 2 ] && job lane | grep -qFx '        run: tar -xf "$RUNNER_TEMP/runner-inputs.tar"' \
    && job lane | grep -qFx '        run: .github/scripts/ci-lane.sh "$LANE"' \
    || fail "the lane job must unpack runner inputs and call ci-lane.sh \"\$LANE\""

  [ "$(job lane | grep -c 'uses: actions/upload-artifact@')" = 1 ] \
    || fail "each lane must upload evidence through the single matrix upload"

  flat="^  step \"[^\"]*\" ([^|;&']|'[^']*')+\$|^  # |^\$"
  nonflat() { body "$1" | grep -vE "$flat" || true; }
  for fn in $listed; do
    [ -z "$(nonflat "$fn")" ] || fail "$fn is not a flat list of steps: $(nonflat "$fn" | head -1)"
  done
  [ "$(steps build | tr '\n' '|')" = 'project build|lake build --wfail "${targets[@]}"|standalone_gate|pack_tree|' ] \
    || fail "build runs more than the projection, the gate build, the ldd check and the pack, so code an agent can merge could run before the tree is packed"
  for fn in $listed; do
    [ "$(steps "$fn")" = "$(sed -n "s/^$fn|//p" <<<"$inventory")" ] \
      || fail "$fn does not run exactly the inventory's steps, in order: $(diff <(sed -n "s/^$fn|//p" <<<"$inventory") <(steps "$fn") | grep -m 2 '^[<>]' | tr '\n' ' ')"
  done
  [ "$(steps core | tail -1)" = 'in_unit check/run-boundary .github/scripts/run-boundary.sh' ] \
    || fail "run/ does not go last in core, so a later step could run with examples/ moved aside"
  [ "$(steps eval_lane | head -1)" = 'lake exe mitos-gate accept --all --lint-only' ] \
    || fail "the eval lane builds a judged workspace before gate 1"
  [ "$(steps eval_mutants | head -1)" = 'lake exe mitos-gate accept --all --lint-only' ] \
    || fail "the mutant lane builds a judged workspace before gate 1"
  [ "$(steps accept | tr '\n' '|')" = 'lake exe mitos-gate accept --all --lint-only|lake exe mitos-gate accept --all --judge|' ] \
    || fail "accept does not lint every plugin before it judges them"
  body rules | grep -qE '(^|[^A-Za-z0-9_./-])lake( |$)' && fail "rules runs Lake, so a red build would hide it"

  # A plain `lake build` exits 0 on a warning. `warningAsError` misses Lake's own, such as a missing
  # `module` header. The programs of `lake test` for the root and run/ come from builds pinned here.
  local file
  for file in "$lane" "$root"/.github/scripts/{mutants-warn,oracles,units-report}.sh "$root"/.github/workflows/*.yml; do
    got=$(grep -vE '^[[:space:]]*#' "$file" \
      | grep -oE "(^|[^[:alnum:]_./-])lake(( (--dir|-d) [^ ]+)? build| (--dir|-d) eval/[a-z]+ test)( [^ ')]+)?" \
      | grep -vE ' (build|test) --wfail$| build --no-build$' || true)
    [ -z "$got" ] || fail "${file##*/} runs $(head -1 <<<"$got") without --wfail right after the command, so a warning passes"
  done
  [ "$(grep -cFx 'lake --dir run build --wfail || status=$?' "$root/.github/scripts/run-boundary.sh")" = 1 ] \
    || fail "run-boundary.sh does not build run/ with --wfail, so a warning passes"

  if sed 1d "$lane" | grep -nE '\|\| *(true|:)|\|\| *exit 0|set \+o|set \+[a-z]*e|continue-on-error|trap |LAKE_|GITHUB_ENV|^[[:space:]]*(unset|export|declare -x) |--unset|(^|[^[:alnum:]_./-])(env|exec)([^[:alnum:]_-]|$)' >&2 ||
    grep -nE '(^|[^[:alnum:]_-])sudo( |$)' "$lane" >&2; then
    fail "ci-lane.sh can swallow a failure or change the environment of Lake"
  fi
  return 0
}

if [ $# -eq 1 ]; then check "$1"; exit; fi
check "$here"
printf 'ok   the lanes, the inventory, the glue and the step shape hold\n'

scratch=$(mktemp -d); trap 'rm -rf "$scratch"' EXIT
(
  cd "$here"
  GITHUB_SHA=$(git rev-parse HEAD)
  export GITHUB_SHA RUNNER_TEMP="$scratch"
  .github/scripts/runner-inputs.sh pack
  # Independent of the packer's lists. The whole protocol and the executable
  # sources are required. No gate sources, checkout, docs or unrelated tests.
  {
    git ls-files -z -- .github/actions/setup/action.yml \
      .github/scripts/{ci-lane,runner-inputs,background,install-elan,install-bubblewrap,install-toolchains}.sh \
      lean-toolchain lake-manifest.json core/{lakefile.toml,lake-manifest.json,MitosTable.lean,Mitos,MitosProtocol} \
      examples/acme tests/contracts/{extract.json,run.jsonl,web/go.mod,sdk/go.mod} run ':!run/README.md'
    printf '%s\0' runner-revision runner-digests
  } | LC_ALL=C sort -z > "$scratch/expected"
  mkdir "$scratch/work"
  cd "$scratch/work"
  tar xf "$scratch/runner-inputs.tar"
  find . ! -type d -printf '%P\0' | LC_ALL=C sort -z | cmp - "$scratch/expected" \
    || fail 'runner archive differs from the reviewed input contract'
  # Exercise source drift in an isolated copy. The packer must refuse the
  # same edit both before and after staging, even though it is a tracked path.
  (
    cp -R . "$scratch/pack"
    cd "$scratch/pack"
    export RUNNER_TEMP="$scratch/repack"
    mkdir "$RUNNER_TEMP"
    git init -q
    git add -A
    git -c user.name=fixture -c user.email=fixture@example.invalid -c commit.gpgsign=false \
      -c core.hooksPath=/dev/null commit -qm fixture
    .github/scripts/runner-inputs.sh pack
    reject_drift() {
      if .github/scripts/runner-inputs.sh pack > "$scratch/rejected" 2>&1; then fail "packed $1 contract drift"; fi
      grep -qF 'contract fixtures differ from the revision' "$scratch/rejected" || fail "wrong refusal for $1 drift"
    }
    printf ' ' >> tests/contracts/extract.json
    reject_drift unstaged
    git add tests/contracts/extract.json
    reject_drift staged
  )
  mkdir -p .lake/build/bin core/.lake/packages
  cp /bin/true .lake/build/bin/mitos-gate
  inputs=.github/scripts/runner-inputs.sh
  "$inputs" check
  bash run/RunTest/mkfixtures.sh "$scratch/fixtures" >/dev/null
  grep -q 'module example.com/web' "$scratch/fixtures/web/go.mod"
  reject() {
    if "$inputs" check 2>/dev/null; then fail "runner accepted $1"; fi
  }
  GITHUB_SHA=wrong reject 'another commit'
  for file in tests/contracts/{extract.json,run.jsonl,web/go.mod,sdk/go.mod} run/Product.lean run/Main.lean run/RunTest/Suite/Graph.lean; do
    mv "$file" "$scratch/omitted"
    reject "an omitted $file"
    mv "$scratch/omitted" "$file"
  done
  cp tests/contracts/run.jsonl "$scratch/replies"
  printf ' ' >> tests/contracts/run.jsonl
  reject 'stale worker replies'
  mv "$scratch/replies" tests/contracts/run.jsonl
  mv run/MitosRun/Git.lean "$scratch/nested"
  ln -s "$scratch/nested" run/MitosRun/Git.lean
  reject 'a symlink to identical bytes inside a source tree'
  mv -Tf "$scratch/nested" run/MitosRun/Git.lean
  touch tests/contracts/unreviewed
  reject 'an undeclared fixture'
  mv tests/contracts/unreviewed "$scratch/extra-fixture"
  mv core/MitosProtocol/Identifier.lean "$scratch/identifier"
  reject 'a missing shared identifier module'
  mv "$scratch/identifier" core/MitosProtocol/Identifier.lean
  mv core/MitosProtocol/PathList.lean "$scratch/path-list"
  reject 'a missing shared path-list module'
  mv "$scratch/path-list" core/MitosProtocol/PathList.lean
  mv core/MitosProtocol/PathClass.lean "$scratch/path-class"
  reject 'a missing shared path-class module'
  mv "$scratch/path-class" core/MitosProtocol/PathClass.lean
  mv core/MitosProtocol/ByteSplit.lean "$scratch/byte-split"
  reject 'a missing shared byte-split module'
  mv "$scratch/byte-split" core/MitosProtocol/ByteSplit.lean
  mv run/RunTest/mkfixtures.sh "$scratch/fixture"
  reject 'a missing fixture script'
  ln -s "$scratch/fixture" run/RunTest/mkfixtures.sh
  reject 'a symlink in place of the fixture script'
  mv -Tf "$scratch/fixture" run/RunTest/mkfixtures.sh
  mkdir docs
  touch docs/process.md
  reject 'an omitted input'
  mv docs/process.md "$scratch/extra"
  "$inputs" check
  git init -q "$scratch"
  reject 'history in a parent directory'
  git init -q
  reject 'a checkout'
)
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
mutate oracle-test-dropped "$sh" $'  step "The Go and Lean oracles pass eval/oracle/test.sh with the pinned Go and the vendored L4YAML: refresh.sh writes and checks a corpus, and every planted mutant is caught" oracle_test\n' ''
mutate missing-eval-lane "$sh" 'core kernel eval eval-1 gate-tests-0' 'core kernel eval-1 gate-tests-0'
mutate missing-mutant-lane "$sh" 'core kernel eval eval-1 gate-tests-0' 'core kernel eval gate-tests-0'
mutate split-eval-lane "$sh" 'core kernel eval eval-1 gate-tests-0' 'core kernel eval eval-1 eval-2 gate-tests-0'
mutate missing-kernel-lane "$sh" 'core kernel eval eval-1 gate-tests-0' 'core eval eval-1 gate-tests-0'
mutate eval-dispatch-noop "$sh" '      eval) eval_lane ;;' '      eval) : ;;'
mutate mutant-dispatch-noop "$sh" '      eval-1) eval_mutants ;;' '      eval-1) : ;;'
mutate mutant-dispatch-to-eval "$sh" '      eval-1) eval_mutants ;;' '      eval-1) eval_lane ;;'
mutate missing-mutant-tests "$sh" ' lake --dir eval/mutants test --wfail -- --jobs 2' ' true -- --jobs 2'
mutate swallowed-mutant-tests "$sh" '--record-dir "$out/mutants"' '--record-dir "$out/mutants" || true'
mutate partial-mutant-tests "$sh" ' eval/mutants test --wfail -- ' ' eval/mutants test --wfail -- --suite Gen '
mutate listed-mutant-tests "$sh" ' eval/mutants test --wfail -- ' ' eval/mutants test --wfail -- --list '
mutate one-mutant-shard "$sh" ' eval/mutants test --wfail -- ' ' eval/mutants test --wfail -- --shard 0/2 '
mutate comparator-not-paranoid "$sh" "mitos-gate core --paranoid" "mitos-gate core"
mutate set-plus-e "$sh" 'cd "$(dirname "$0")/../.."' $'set +e\ncd "$(dirname "$0")/../.."'
mutate set-o-errexit "$sh" $'cd "$(dirname "$0")/../.."\n' $'cd "$(dirname "$0")/../.."\nset +o errexit\n'
mutate lake-cache-on "$sh" 'cd "$(dirname "$0")/../.."' $'export LAKE_NO_CACHE=0\ncd "$(dirname "$0")/../.."'
mutate env-i-in-scorecard "$sh" $'  lake --dir eval/score build --wfail\n' $'  env -i HOME="$HOME" PATH="$PATH" lake --dir eval/score build --wfail\n'
mutate sudo-lake-in-scorecard "$sh" $'  lake --dir eval/score build --wfail\n' $'  sudo lake --dir eval/score build --wfail\n'
mutate empty-env-in-mutants "$sh" ' lake --dir eval/mutants test' ' env -i lake --dir eval/mutants test'
mutate handover-after-lane "$sh" $'    step "The handed-over tree is complete, so this lane compiles none of it" handover_is_complete\n    fi\n' \
  $'    fi\n'
mutate skip-runner-check "$sh" '.github/scripts/runner-inputs.sh check' 'true'
mutate handover-fewer-targets "$sh" 'lake build --no-build "${targets[@]}";' 'lake build --no-build;'
mutate warnings-pass-in-build "$sh" 'lake build --wfail "${targets[@]}"' 'lake build "${targets[@]}"'
mutate warnings-pass-in-core "$sh" 'lake --dir core build --wfail' 'lake --dir core build'
mutate acme-on-the-runner "$sh" 'lake exe mitos-gate sandbox build --workspace examples/acme' "bash -c 'cd examples/acme && lake build --wfail'"
mutate scorer-rebuilds-acme "$sh" 'eval/score build --no-build acme/Models acme/Plugins' 'eval/score build --wfail acme/Models acme/Plugins'
mutate warnings-pass-in-diff .github/scripts/oracles.sh 'eval/diff build --wfail' 'eval/diff build'
mutate warnings-pass-in-diff-test .github/scripts/oracles.sh 'eval/diff test --wfail' 'eval/diff test'
mutate warnings-pass-in-score "$sh" 'eval/score build --wfail' 'eval/score build'
mutate warnings-pass-in-mutants "$sh" 'eval/mutants test --wfail -- ' 'eval/mutants test -- --wfail '
nightly=.github/workflows/nightly.yml canary=.github/workflows/canary.yml bench=.github/workflows/bench.yml
mutate warnings-pass-in-nightly-root "$nightly" ' - run: lake build --wfail' ' - run: lake build'
mutate warnings-pass-in-nightly-mutants "$nightly" 'eval/mutants build --wfail' 'eval/mutants build'
mutate warnings-pass-in-nightly-score "$nightly" 'eval/score build --wfail' 'eval/score build'
mutate warnings-pass-in-nightly-diff "$nightly" 'eval/diff build --wfail' 'eval/diff build'
mutate warnings-pass-in-nightly-diff-test "$nightly" 'eval/diff test --wfail' 'eval/diff test'
mutate warnings-pass-in-nightly-gate "$nightly" 'lake build --wfail mitos-gate' 'lake build mitos-gate'
mutate warnings-pass-in-nightly-run "$nightly" 'run build --wfail mitos' 'run build mitos'
mutate warnings-pass-in-canary "$canary" $'lake build --wfail\n          (cd core' $'lake build\n          (cd core'
mutate warnings-pass-in-canary-lint "$canary" 'lake build --wfail LintLibraries' 'lake build LintLibraries'
mutate warnings-pass-in-canary-mutants "$canary" $'eval/mutants build --wfail\n          lake' $'eval/mutants build\n          lake'
mutate warnings-pass-in-bench-gate "$bench" 'lake build --wfail mitos-gate' 'lake build mitos-gate'
mutate warnings-pass-in-bench-run "$bench" 'lake -d run build --wfail' 'lake -d run build'
mutate warnings-pass-in-mutants-warn .github/scripts/mutants-warn.sh 'eval/mutants build --wfail' 'eval/mutants build'
mutate warnings-pass-in-units-report .github/scripts/units-report.sh 'lake build --wfail' 'lake build'
mutate warnings-pass-in-run .github/scripts/run-boundary.sh 'run build --wfail' 'run build'
mutate impl-in-build "$sh" '  step "The gate binary does not need the toolchain at runtime" standalone_gate' \
  $'  step "Build core\'s implementation and proofs" bash -c \'cd core && lake build\'\n  step "The gate binary does not need the toolchain at runtime" standalone_gate'
mutate lint-after-build "$sh" \
  $'  step "Judged files pass gate 1 before any build" lake exe mitos-gate accept --all --lint-only\n  step "Example workspace builds in the sandbox, with no network and only its .lake writable" lake exe mitos-gate sandbox build --workspace examples/acme' \
  $'  step "Example workspace builds in the sandbox, with no network and only its .lake writable" lake exe mitos-gate sandbox build --workspace examples/acme\n  step "Judged files pass gate 1 before any build" lake exe mitos-gate accept --all --lint-only'
mutate lane-missing-from-script "$sh" 'cheat-shard-{0..2} "$@";' 'cheat-shard-{0..2};'
mutate missing-accept-worker "$sh" 'then pr_lanes;' 'then lanes;'
mutate wrong-accept-shard "$sh" '--shard "$1/$accept_shards"' '--shard 0/1'
mutate wrong-accept-jobs "$sh" '--jobs "$accept_jobs"' '--jobs 1'
mutate missing-accept-verification "$sh" 'gate-bin/mitos-gate accept-ci verify' 'echo'
mutate missing-accept-receipt "$sh" '    verified+=(accept)' '    true'
mutate missing-accept-control "$sh" 'else lanes accept; fi' 'else lanes; fi'
mutate native-merge-artifacts "$wf" 'merge-multiple: false' 'merge-multiple: true'
mutate native-drop-surplus "$wf" 'pattern: gate-tests-*' 'pattern: gate-tests-0'
mutate missing-accept-download "$wf" 'pattern: accept-*' 'pattern: accept-1'
mutate misplaced-accept-logs "$wf" 'path: ${{ runner.temp }}/accept-logs' 'path: accept-logs'
mutate stale-build-attempt "$wf" 'attempt: ${{ github.run_attempt }}' 'attempt: 1'
mutate wrong-lane-attempt "$wf" 'MITOS_BUILD_ATTEMPT: ${{ needs.build.outputs.attempt }}' 'MITOS_BUILD_ATTEMPT: 1'
mutate matrix-is-a-list "$wf" '        lane: ${{ fromJSON(needs.build.outputs.lanes) }}' '        lane: [core, eval, gate-tests-0, lean-tests-0, lean-tests-1, lean-tests-2, lean-tests-3, run-tests-0, cheat-shard-0, cheat-shard-1, cheat-shard-2, accept]'
mutate matrix-from-another-output "$wf" 'fromJSON(needs.build.outputs.lanes)' 'fromJSON(needs.build.outputs.other)'
mutate fewer-shards "$sh" 'cheat_shards=3' 'cheat_shards=2'
mutate lean-tests-missing-from-script "$sh" 'gate-tests-0 lean-tests-{0..3} ' 'gate-tests-0 '
mutate lean-tests-lane-dropped "$sh" 'gate-tests-0 lean-tests-{0..3} ' 'gate-tests-0 lean-tests-{0..2} '
mutate lean-tests-not-verified "$sh" 'shard_dirs lean-test-logs lean-tests "$lean_test_shards"' 'shard_dirs lean-test-logs lean-tests-x "$lean_test_shards"'
mutate native-executor-omitted "$sh" 'mitos-test --native' 'mitos-test'
mutate native-verification-omitted "$sh" 'suites verify --native' 'suites verify'
mutate native-no-record "$sh" ' --record-dir "$out"' ''
mutate lean-tests-no-record "$sh" '$1/$lean_test_shards" --record-dir "$out"' '$1/$lean_test_shards"'
mutate lean-tests-swallowed "$sh" '$1/$lean_test_shards" --record-dir "$out"' '$1/$lean_test_shards" --record-dir "$out" || true'
mutate native-swallowed "$sh" '--record-dir "$out"' '--record-dir "$out" || true'
mutate lean-tests-dispatch-noop "$sh" '      lean-tests-*) lean_tests "${lane#lean-tests-}" ;;' '      lean-tests-*) : ;;'
mutate duplicate-evidence-upload "$wf" '        run: .github/scripts/ci-lane.sh "$LANE"' $'        run: .github/scripts/ci-lane.sh "$LANE"\n      - uses: actions/upload-artifact@v4'
mutate run-tests-not-verified "$sh" '--shards 1 run-test-logs/run-tests-0' '--shards 1 run-test-logs/run-tests-x'
mutate run-tests-no-record "$sh" 'run test -- --record-dir "$out"' 'run test'
mutate run-tests-noop "$sh" 'run-tests-0) MITOS_UNIT_COMMANDS=extract run_tests ;;' 'run-tests-0) : ;;'
mutate run-tests-twice "$sh" 'run-tests-0) MITOS_UNIT_COMMANDS=extract run_tests ;;' 'run-tests-0) MITOS_UNIT_COMMANDS=extract run_tests; MITOS_UNIT_COMMANDS=extract run_tests ;;'
mutate test-driver-not-built "$sh" 'mitos-gate mitos-test MitosGateSuites' 'mitos-gate MitosGateSuites'
mutate suites-not-built "$sh" ' mitos-test MitosGateSuites ' ' mitos-test '
mutate bench-suites-not-built "$sh" ' MitosGateSuites BenchSuites PRSuites)' ' MitosGateSuites PRSuites)'
mutate pr-suites-not-built "$sh" ' BenchSuites PRSuites)' ' BenchSuites)'
mutate rules-builds "$sh" '  step "No tracked file lies under a .lake directory"' $'  step "Build" lake build\n  step "No tracked file lies under a .lake directory"'
mutate run-not-last "$sh" '  step "run/ requires only core, it builds with examples/ moved aside, and each executable root has a public main" in_unit check/run-boundary .github/scripts/run-boundary.sh' \
  $'  step "run/ requires only core, it builds with examples/ moved aside, and each executable root has a public main" in_unit check/run-boundary .github/scripts/run-boundary.sh\n  step "Import rule again" lake exe mitos-gate imports'
mutate logs-packed "$sh" '--exclude=.lake/cheats --exclude=.lake/mutants ' ''
mutate lane-runs-own-command "$wf" '        run: .github/scripts/ci-lane.sh "$LANE"' $'        run: .github/scripts/ci-lane.sh "$LANE"\n      - run: lake build'
mutate dispatch-core-noop "$sh" '      core) core ;;' '      core) : ;;'
mutate dispatch-kernel-noop "$sh" '      kernel) kernel ;;' '      kernel) : ;;'
mutate kernel-check-swallowed "$sh" "'cd core && lake check'" "'cd core && lake check || true'"
mutate units-not-listed "$sh" ' .lake/build/bin/mitos-gate units plan' ' true'
mutate unit-not-restricted "$sh" 'mitos-gate units run "$@"; }' 'true; "$@"; }'
ora=.github/scripts/oracles.sh
mutate oracle-interpreter "$ora" '#!/usr/bin/env bash' '#!/bin/true'
mutate oracle-swallowed "$ora" 'eval/oracle/test.sh' 'eval/oracle/test.sh || true'
mutate oracle-import-fixture-dropped "$ora" 'testdata/{headers,workspace,mitos}' 'testdata/headers'
mutate oracle-cache-on "$ora" 'set -euo pipefail' $'set -euo pipefail\nexport LAKE_NO_CACHE=0'
mutate runner-commands-not-limited "$sh" 'MITOS_UNIT_COMMANDS=extract run_tests' 'run_tests'
mutate fixtures-not-restricted "$sh" '    in_unit "${f%/}" eval/score' '    eval/score'
mutate oracles-not-restricted "$sh" '  in_unit check/oracles .github/scripts/oracles.sh oracle' '  .github/scripts/oracles.sh oracle'
mutate kernel-not-built-first "$sh" $'needs, and a view cannot write packages.\n  step "Core builds with no warning" lake --dir core build --wfail\n' $'needs, and a view cannot write packages.\n'
mutate kernel-not-restricted "$sh" ' in_unit check/kernel bash' ' bash'
mutate kernel-not-projected "$sh" $'    elif [ "$lane" = kernel ]; then\n      step "On a pull request, delete the files this lane does not read" project "$lane"\n' ''
mutate dispatch-rules-noop "$sh" '  rules) rules ;;' '  rules) : ;;'
mutate dispatch-build-noop "$sh" '  build) build ;;' '  build) : ;;'
mutate dispatch-prove-noop "$sh" '  prove) prove ;;' '  prove) : ;;'
mutate step-nop "$sh" 'shift; ( "$@" ); printf' 'shift; printf'
mutate step-echo-swallow "$sh" '( "$@" );' '( "$@" ) || echo failed;'
mutate core-redefined "$sh" $'\n# --- dispatch' $'\ncore() {\n  :\n}\n\n# --- dispatch'
mutate scorecard-dead-copy "$sh" $'scorecard() {\n' $'scorecard() {\n  :\n}\n\nscorecard_kept() {\n'
mutate gate-tests-not-verified "$sh" 'shard_dirs gate-test-logs gate-tests "$gate_test_shards"' 'shard_dirs gate-test-logs gate-tests-x "$gate_test_shards"'
mutate cheat-shards-not-read "$sh" 'shard_dirs shards cheat-shard "$cheat_shards"' 'shard_dirs shards cheat-shard-x "$cheat_shards"'
mutate gate-tests-wrong-count "$sh" '--job "lane=$LANES" --shards "$gate_test_shards" "${dirs[@]}"' '--job "lane=$LANES" --shards 2 "${dirs[@]}"'
mutate lean-tests-fewer-shards "$sh" '--prefix lean-tests --job "lane=$LANES" --shards "$lean_test_shards"' '--prefix lean-tests --job "lane=$LANES" --shards 2'
mutate gate-tests-constant-status "$sh" '--job "lane=$LANES" --shards "$gate_test_shards"' '--job "lane=success" --shards "$gate_test_shards"'
mutate prove-plan-early-success "$sh" $'verify_selected() {\n' $'verify_selected() {\n  return 0\n'
mutate prove-preflight-early-success "$sh" $'jobs_succeeded() {\n' $'jobs_succeeded() {\n  return 0\n'
mutate prove-stale-input "$sh" 'workflow evidence plan "${jobs[@]}"' 'workflow evidence plan success success skipped "[]"'
mutate prove-missing-confirmation "$sh" 'gate-bin/mitos-gate workflow evidence confirm' 'true'
mutate prove-ignored-failure "$sh" '    verified+=(run-tests)' '    true'
mutate prove-not-run "$wf" '        run: .github/scripts/ci-lane.sh prove' '        run: .github/scripts/ci-lane.sh rules'
mutate prove-folder-moved "$wf" '          path: gate-test-logs' '          path: gate-test-logs-x'
mutate prove-evidence-dropped "$sh" $'  step "The evidence of every lane family that build selected" verify_selected\n' ''
mutate prove-units-unchecked "$sh" $'  step "Every suite has a row in the table of CI units" gate-bin/mitos-gate units check .\n' ''
mutate prove-results-unchecked "$sh" $'  step "Every job before prove succeeded, and the lanes ran exactly when build selected some" jobs_succeeded\n' ''
mutate prove-gate-unpacked-late "$sh" $'  step "The gate binary that the build job linked and checked" unpack_gate\n  step "The evidence of every lane family that build selected" verify_selected\n' \
  $'  step "The evidence of every lane family that build selected" verify_selected\n  step "The gate binary that the build job linked and checked" unpack_gate\n'
mutate prove-selects-one-lane "$sh" $'prove() {\n' $'prove() {\n  SELECTED=\'["core"]\'\n'
mutate prove-selects-every-lane "$sh" $'prove() {\n' $'prove() {\n  SELECTED=$(lanes | jq -Rnc \'[inputs]\')\n'
mutate select-dispatch-noop "$sh" '  select) select_lanes ;;' '  select) : ;;'
mutate project-dropped-from-build "$sh" $'  step "On a pull request, delete the files no lane reads, so the tree every lane takes cannot depend on them" project build\n' ''
mutate project-dropped-from-lanes "$sh" $'    step "On a pull request, delete the files this lane does not read" project "$lane"\n' ''
mutate project-of-another-job "$sh" 'project "$lane"' 'project eval'
mutate project-after-handover "$sh" $'    step "On a pull request, delete the files this lane does not read" project "$lane"\n      step "The handed-over tree is complete, so this lane compiles none of it" handover_is_complete\n' \
  $'    step "The handed-over tree is complete, so this lane compiles none of it" handover_is_complete\n    step "On a pull request, delete the files this lane does not read" project "$lane"\n'
mutate project-after-build "$sh" $'  step "On a pull request, delete the files no lane reads, so the tree every lane takes cannot depend on them" project build\n  step "Build the gate, its test driver and fixtures" lake build --wfail "${targets[@]}"\n' \
  $'  step "Build the gate, its test driver and fixtures" lake build --wfail "${targets[@]}"\n  step "On a pull request, delete the files no lane reads, so the tree every lane takes cannot depend on them" project build\n'
mutate select-step-after-build "$wf" $'      - name: Choose the lanes by main\'s table, before any code of the pull request runs\n        id: select\n        run: .github/scripts/ci-lane.sh select\n      - name: Build the gate once, and pack the tree\n        run: .github/scripts/ci-lane.sh build\n' \
  $'      - name: Build the gate once, and pack the tree\n        run: .github/scripts/ci-lane.sh build\n      - name: Choose the lanes by main\'s table, before any code of the pull request runs\n        id: select\n        run: .github/scripts/ci-lane.sh select\n'
mutate selector-from-the-checkout "$sh" 'selector=gate/MitosGate/Workflow/CiSelect.lean' 'selector=gate/MitosGate/Workflow/Other.lean'
