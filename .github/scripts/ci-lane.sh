#!/usr/bin/env bash
#   ci-lane.sh rules     Lean-free rule and script tests. They need no build, so they report even when the build is red.
#   ci-lane.sh select    The build job's first step: the lanes this run needs, as the job output `lanes`
#                        (gate/MitosGate/Workflow/CiSelect.lean holds the table, as the base commit has it),
#                        and `impl_changed`, whether a pull request changes a core/Mitos/Impl Lean file.
#   ci-lane.sh build     Compile the gate and core's spec once, check the gate binary, pack the tree for the
#                        lanes and prove (and, in main-cache.yml, for main's cache).
#   ci-lane.sh <lane>    One lane of the `lane` matrix, on the tree that the build job packed.
#   ci-lane.sh prove     The prove job: every job succeeded, and the evidence of every lane family that build
#                        selected verifies, with the gate binary from the build job's tree.
#   ci-lane.sh --lanes   Full serial inventory used on main and manual dispatch.
#   ci-lane.sh --pr-lanes   Full PR inventory. The select step reports the active lanes.
set -euo pipefail
cd "$(dirname "$0")/../.."

# The last one is the one module of the pinned packages that run/ needs and nothing else here builds. The run-boundary
# step sees the packages read-only.
targets=(mitos-gate mitos-test MitosGateSuites BenchSuites PRSuites +Cli.Basic:c.o)
gate_test_shards=1
# Each shard needs a suite that always runs (`always` in gate/MitosGate/Workflow/Units.lean), or a run that skips
# all others has an empty one, which fails.
lean_test_shards=4
cheat_shards=3
accept_shards=1
accept_jobs=5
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
# A command with only the files that the CI unit named first declares (gate/MitosGate/UnitView.lean), unless this run
# skips the unit.
in_unit() { if skipped "$1"; then not_run "$1"; else .lake/build/bin/mitos-gate units run "$@"; fi; }
# skips <folder>...: the units below these folders that this run skips, as options. units-report.sh chose them.
skips() {
  local -a paths
  local p d
  read -ra paths <<< "${SKIP:-}"
  for p in "${paths[@]}"; do
    for d in "$@"; do if [[ $p == "$d"* ]]; then printf '%s\n' --skip "$p"; fi; done
  done
}
# skipped <unit>...: this run skips each of these units.
skipped() {
  local u
  for u in "$@"; do [[ " ${SKIP:-} " == *" $u "* ]] || return 1; done
}
not_run() { echo "This run skips $1, because main's ledger holds a pass of it"; }
step() { printf '::group::%s\n' "$1"; shift; ( "$@" ); printf '::endgroup::\n'; }

# --- helpers that a step calls ---------------------------------------------------------------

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

classify() {
  local rev=$1 verb=$2 input=$3 result=$4 dir="$RUNNER_TEMP/ci-select-$2"
  shift 4
  rm -f "$result" &&
    mkdir -p "$dir" &&
    git cat-file blob "$rev:lean-toolchain" > "$dir/lean-toolchain" &&
    git cat-file blob "$rev:$selector" > "$dir/CiSelect.lean" &&
    printf '\ndef main (args : List String) : IO UInt32 := MitosGate.Workflow.CiSelect.cli args\n' \
      >> "$dir/CiSelect.lean" &&
    (cd "$dir" && timeout 120 lean -DwarningAsError=true --run CiSelect.lean "$verb" "$input" "$result" "$@" > "$dir/stdout") &&
    { [ ! -s "$dir/stdout" ] || { echo "::warning::the selector printed to stdout:"; head -n 20 "$dir/stdout" | sed 's/^/    | /'; false; }; } &&
    [ -f "$result" ]
}

select_lanes() {
  local all chosen='' names impl=true
  mapfile -t names < <(event_lanes)
  all=$(printf '%s\n' "${names[@]}" | jq -Rnc '[inputs]')
  if [ "${GITHUB_EVENT_NAME:-}" = pull_request ] &&
    git diff-tree -r --no-renames --name-only -z HEAD^1 HEAD > "$RUNNER_TEMP/changed" &&
    { grep -qz '^core/Mitos/Impl/.*\.lean$' "$RUNNER_TEMP/changed" || impl=false; } &&
    classify HEAD^1 select "$RUNNER_TEMP/changed" "$RUNNER_TEMP/chosen" "${names[@]}" &&
    chosen=$(selected_lanes < "$RUNNER_TEMP/chosen") &&
    jq -e --argjson all "$all" 'all(.[]; . as $l | $all | index($l) != null)' <<< "$chosen" > /dev/null
  then
    echo "Lanes for this diff: $chosen"
  else
    chosen=$all
    echo "Every lane runs: this is not a pull request, or the selection failed."
  fi
  printf '%s\n' "$chosen" > "$RUNNER_TEMP/selected-lanes.json"
  printf 'lanes=%s\nimpl_changed=%s\n' "$chosen" "$impl" >> "$GITHUB_OUTPUT"
}

project() {
  [ "${GITHUB_EVENT_NAME:-}" = pull_request ] || return 0
  git ls-files -z > "$RUNNER_TEMP/tracked"
  classify HEAD drop "$RUNNER_TEMP/tracked" "$RUNNER_TEMP/dropped" "$1" || return 1
  xargs -0 -r rm -f -- < "$RUNNER_TEMP/dropped"
  echo "Deleted $(tr -cd '\0' < "$RUNNER_TEMP/dropped" | wc -c) tracked files that $1 does not read."
}

selected_lanes() {
  jq -ecs --argjson n "$accept_shards" 'if length == 1 and (.[0] | type == "array" and all(.[]; type == "string"))
    then .[0] else empty end |
    select(length == ([.[]] | unique | length) and
      (map(select(test("^accept(-|$)"))) | sort | . == [] or . == ["accept"] or . == ([range($n) | "accept-\(.)"] | sort)) and
      (map(select(test("^eval(-|$)"))) | sort | . == [] or . == ["eval", "eval-1"]) and
      (map(select(test("^(lean|run)-tests(-|$)"))) | sort |
        . == [] or . == ["lean-tests-0", "lean-tests-1", "lean-tests-2", "lean-tests-3", "run-tests-0"]))'
}

# Independent preflight. A failed or missing job must stop prove before it unpacks a binary.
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

# Only a successful verifier call produces a receipt, or the skip of check/gate-tests or check/run. The gate checks their exact order and set.
verify_selected() {
  local fams dirs skip
  local -a jobs=("$RULES" "$BUILD" "$LANES" "$SELECTED" --accept-shards "$accept_shards") verified=()
  fams=$(gate-bin/mitos-gate workflow evidence plan "${jobs[@]}")
  if grep -qxF gate-tests <<< "$fams"; then
    if skipped check/gate-tests; then
      not_run check/gate-tests
    else
      mapfile -t dirs < <(shard_dirs gate-test-logs gate-tests "$gate_test_shards")
      gate-bin/mitos-gate suites verify --native --job "lane=$LANES" --shards "$gate_test_shards" "${dirs[@]}"
    fi
    verified+=(gate-tests)
  fi
  if grep -qxF lean-tests <<< "$fams"; then
    mapfile -t dirs < <(shard_dirs lean-test-logs lean-tests "$lean_test_shards")
    mapfile -t skip < <(skips gate-test/ tools/)
    gate-bin/mitos-gate suites verify --prefix lean-tests --job "lane=$LANES" --shards "$lean_test_shards" "${skip[@]}" "${dirs[@]}"
    verified+=(lean-tests)
  fi
  if grep -qxF run-tests <<< "$fams"; then
    if skipped check/run; then
      not_run check/run
    else
      gate-bin/mitos-gate suites verify --prefix run-tests --job "lane=$LANES" --shards 1 run-test-logs/run-tests-0
    fi
    verified+=(run-tests)
  fi
  if grep -qxF cheat-shard <<< "$fams"; then
    mapfile -t dirs < <(shard_dirs shards cheat-shard "$cheat_shards")
    mapfile -t skip < <(skips eval/cheats/)
    gate-bin/mitos-gate cheats aggregate "${skip[@]}" --checks "$BUILD" --shards "$LANES" --merged merged "${dirs[@]}"
    [ -n "$(ls -A merged 2>/dev/null)" ] || { echo "::error::the cheat aggregate wrote no merged logs"; return 1; }
    verified+=(cheat-shard)
  fi
  if grep -qxF accept <<< "$fams"; then
    mapfile -t skip < <(skips examples/acme/Plugins/)
    gate-bin/mitos-gate accept-ci verify "${skip[@]}" --shards "$accept_shards" "$LANES" "$RUNNER_TEMP/accept-logs"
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

trace_labels() {
  in_unit check/oracles .github/scripts/oracles.sh trace-labels
}

# All fixtures or none, because the comment on the pull request compares the whole scorecard with main's.
scorecard() {
  local -a fixtures=(eval/fixtures/*/)
  local f
  lake --dir eval/score build --wfail
  mkdir -p "$out"
  if skipped "${fixtures[@]%/}"; then
    echo "No scorecard: main's ledger holds a pass of every fixture." > "$out/scorecard.md"
  else
    : > "$out/scorecard.md"
    for f in "${fixtures[@]%/}"; do
      SKIP='' in_unit "$f" eval/score/.lake/build/bin/mitos-score "$f" >> "$out/scorecard.md"
      echo >> "$out/scorecard.md"
    done
  fi
  cat "$out/scorecard.md"
  cat "$out/scorecard.md" >> "${GITHUB_STEP_SUMMARY:-/dev/null}"
}

# The program `mitos` of cli/ and its proofs. Its reader for Go needs the pinned Go. This runs unless the diff shows that
# nothing of it changed, so a diff that cannot be read runs it.
cli_tests() {
  if [ "${GITHUB_EVENT_NAME:-}" = pull_request ] &&
    git diff --quiet HEAD^1 HEAD -- cli mitos.toml eval/oracle/trace/testdata/status/repos '*lean-toolchain' '*lake-manifest.json' \
      eval/diff/.go-version .github/scripts/ci-lane.sh; then
    echo "This run skips cli/, because the pull request changes nothing that it reads"
    return
  fi
  .github/scripts/install-go.sh
  PATH="$RUNNER_TEMP/go-$(tr -d '[:space:]' < eval/diff/.go-version)/go/bin:$PATH"
  lake --dir cli build --wfail mitos-cli-test
  lake --dir cli test
  lake --dir cli/proofs build --wfail
}

cheat_run() {
  rm -rf .lake/cheats
  mkdir -p .lake/cheats
  local status=0
  local -a skip
  mapfile -t skip < <(skips eval/cheats/)
  .lake/build/bin/mitos-gate cheats --jobs 4 --timeout 600 --shard "$1/$cheat_shards" "${skip[@]}" \
    > .lake/cheats/table.txt || status=$?
  printf '%s\n' "$status" > .lake/cheats/shard-exit
  if [ "$status" -eq 0 ] && [ ! -s .lake/cheats/shard-cases ]; then
    echo "shard-cases is empty, so the shard did not record the names it ran" >&2
    status=1
  fi
  cat .lake/cheats/table.txt
  mkdir -p "$out"
  cp -a .lake/cheats/. "$out"/
  return "$status"
}

# --- the jobs and lanes: lists of steps (ci-lane.test.sh runs them on stubs) ------------------

# Two steps of the rules compare vendored folders with the event of the CI run. On a checkout there is no event, so they
# compare with main. Without main, or with changes that are not committed, they compare with upstream.
event_of_checkout() {
  [ "${GITHUB_ACTIONS:-}" != true ] && [ -z "${EVENT_NAME:-}" ] || return 0
  local main=''
  if [ -z "$(git status --porcelain -- gate/vendor .claude/skills/pstack)" ]; then
    main=$(git merge-base HEAD origin/main 2>/dev/null || git merge-base HEAD main 2>/dev/null) || main=''
  fi
  HEAD_SHA=$(git rev-parse HEAD)
  export EVENT_NAME=push HEAD_SHA BEFORE_SHA=$main
}

rules() {
  event_of_checkout
  step "The skill copies under .agents/ equal their sources" python3 .agents/scripts/agents-skills.py check
  step "Every relative link in the docs, and every repository path the rule files name, is in the tree" python3 -I .github/scripts/doc-links.py
  step "Only a matching main sandbox build can warm eval" python3 -I .github/scripts/acme-build.test.py
  step "A dead link, a dead path and an empty listing fail that check" python3 -I .github/scripts/doc-links.test.py
  step "Vendor checks reject changed bytes, imports and unsafe metadata" .github/scripts/vendor-provenance.test.sh
  step "Changed vendor bytes match their pinned upstream revision" .github/scripts/vendor-provenance.sh --if-changed
  step "The pstack sync and check scripts copy upstream bytes and refuse a changed one" .claude/scripts/pstack.test.sh
  step "Changed vendored pstack bytes match their pinned upstream commit" .claude/scripts/check-pstack.sh --if-changed
  step "The tests of the agent hooks and scripts" .github/scripts/agent-tests.sh
  step "A failing agent test, a new one and a folder with none fail that step" .github/scripts/agent-tests.test.sh
  step "A never-started jobless run does not fail cancel-superseded" .github/scripts/cancel-superseded.test.sh
  step "The Lean bump script keeps Mathlib on the candidate toolchain" .github/scripts/bump-lean.test.sh
  step "A command that setup starts in the background fails the step that waits for it, with its log" .github/scripts/background.test.sh
  step "Lane selection and projection fail closed, prove checks what build selected, and CiSelect.lean holds no refused construct" .github/scripts/ci-select.test.sh
  step "Every lane is listed, runs its checks and fails when one of them fails" .github/scripts/ci-lane.test.sh
  step "No tracked file lies under a .lake directory" .github/scripts/no-tracked-lake.sh
  step "A force-added file under .lake fails that check" .github/scripts/no-tracked-lake.test.sh
  step "shellcheck over the shell scripts under run/" .github/scripts/run-shellcheck.sh
  step "actionlint over the workflow files" .github/scripts/actionlint.sh
}

build() {
  step "On a pull request, delete the files no lane reads, so the tree every lane takes cannot depend on them" project build
  step "Build the gate, its test driver and fixtures" lake build --wfail "${targets[@]}"
  step "The gate binary does not need the toolchain at runtime" standalone_gate
  step "Pack .lake and core/.lake into one file" pack_tree
}

core() {
  step "Every app token is narrowed in trusted" .github/scripts/app-token.test.sh
  step "Nightly baselines select only this repository's main nightly and fail on API errors" .github/scripts/nightly-baseline.test.sh
  step "The ledger of CI units takes only main's own runs, and a pull request's run only for the files it tested" .github/scripts/unit-ledger.test.sh
  step "The nightly ends as the ci run it starts on main ends, and an unknown result fails" .github/scripts/ci-on-main.test.sh
  step "Gate suite execution records require complete current-tree coverage" python3 -I .github/scripts/prove.test.py
  step "Import rule (every layer imports the pinned libraries and its own roots; the spec never imports implementations)" lake exe mitos-gate imports
  step "Every workspace manifest holds core's pins, and Mitos.Core.Spec reaches every spec module" lake exe mitos-gate manifests
  step "The Lean bump replays every fixture on the gate's planner, when an upgrade file changed" .github/scripts/bump-lean.test.sh --planner --if-changed
  step "Core builds with no warning" lake --dir core build --wfail
  step "Core implementation proves the approved Challenge" in_unit check/core-contract .lake/build/bin/mitos-gate core --paranoid
  step "run/ requires only core, it builds with examples/ moved aside, and each executable root has a public main" in_unit check/run-boundary .github/scripts/run-boundary.sh
}

# Its own lane, so that a pull request that leaves core, the pins and .github/ alone skips it: the
# replay takes about 150 s and checks nothing else. It uses the gate only to make its view. The
# projection deletes the gate's sources, so this lane does not check the handed-over gate.
kernel() {
  if skipped check/kernel; then not_run check/kernel; return; fi
  # The handed-over tree lacks the modules that only this package needs, and a view cannot write packages.
  step "Core builds with no warning" lake --dir core build --wfail
  step "Core has no sorry and only standard axioms (sandboxed kernel replay)" in_unit check/kernel bash -c 'cd core && lake check'
}

# The scorecard comment reads this lane's artifact. Prove takes this lane's result from the matrix.
eval_lane() {
  step "Judged files pass gate 1 before any build" lake exe mitos-gate accept --all --lint-only
  step "Example workspace builds in the sandbox, with no network and only its .lake writable" lake exe mitos-gate sandbox build --workspace examples/acme
  step "The scorer takes every judged module from that build and elaborates none on the runner" lake --dir eval/score build --no-build acme/Models acme/Plugins
  # Exercise the handoff even before main has published its first build. Keep the
  # original workspace for scoring. Other PRs pay only for the diff.
  if [ "${GITHUB_EVENT_NAME:-}" = pull_request ] && git rev-parse --verify -q HEAD^1 >/dev/null &&
    ! git diff --quiet HEAD^1 HEAD -- .github/scripts/acme-build{,.test}.py .github/workflows/main-cache.yml; then
    step "Replay the example build from a fresh copy of its outputs" python3 -I .github/scripts/acme-build.test.py --replay
  fi
  step "eval/diff builds, its go.mod pins match the fetched GoMod files, and its lake test passes, with mitos-diff --refresh on the pinned Go" diff_runner
  step "The Go and Lean oracles pass eval/oracle/test.sh with the pinned Go and the vendored L4YAML: refresh.sh writes and checks a corpus, and every planted mutant is caught" oracle_test
  step "Scorecard on every fixture (precision and recall per edge type against hand labels)" scorecard
  step "The Lean import reader, its Lake provider rule and the admitted relation match the hand labels of eval/oracle/leanimport, and mitos impact and mitos path those of eval/oracle/leanimpact" lean_imports
  step "The rules of a gRPC trace answer every case of eval/oracle/trace as its hand labels do, but for the listed differences, and no answer is falsely unique" trace_labels
}

# The mutant suites have a runner of their own: beside the oracle on one runner they slowed it from
# about 84 s to about 180 s, and the shared lane was the last to finish in most PR runs. They write
# their logs in a folder of "$out", and prove takes this lane's result from the matrix, not from them.
eval_mutants() {
  local -a suites=(eval/mutants/MutantsTest/Suite/*.lean) skip
  step "Judged files pass gate 1 before any build" lake exe mitos-gate accept --all --lint-only
  # Here and not in a lane of its own, because this lane is short, and it runs for each change that can break cli/.
  step "mitos passes its suites (lake --dir cli test), and its proofs on Mathlib and CSLib build, when a file that they read changed" cli_tests
  if skipped "${suites[@]}"; then not_run "each mutant suite"; return; fi
  mapfile -t skip < <(skips eval/mutants/)
  step "The folder of this lane's evidence exists before the suites write to it" mkdir -p "$out"
  step "The mutant suites: every case prepares as its manifest says and a case claims every Challenge theorem, the runner reuses core's packages without changing or fetching them and stops when one is missing, and its generator, aggregate and refuter do and refuse what they must (lake test)" lake --dir eval/mutants test --wfail -- --jobs 2 "${skip[@]}" --record-dir "$out/mutants"
}

gate_tests() {
  if skipped check/gate-tests; then not_run check/gate-tests; return; fi
  step "Gate suite shard $1 of $gate_test_shards" /usr/bin/time -v .lake/build/bin/mitos-test --native --shard "$1/$gate_test_shards" --record-dir "$out"
}

lean_tests() {
  local -a skip
  mapfile -t skip < <(skips gate-test/ tools/)
  step "Lean test shard $1 of $lean_test_shards (lake test)" lake test -- --jobs 4 --shard "$1/$lean_test_shards" "${skip[@]}" --record-dir "$out"
}

run_tests() {
  if skipped check/run; then not_run check/run; return; fi
  step "The run/ suites (lake --dir run test)" lake --dir run test -- --record-dir "$out"
}

cheat_shard() {
  step "Cheat shard $1 of $cheat_shards" cheat_run "$1"
}

accept() {
  step "Lint every plugin and its model" lake exe mitos-gate accept --all --lint-only
  step "Every plugin is accepted" lake exe mitos-gate accept --all --judge
}

accept_pr() {
  local -a skip
  mapfile -t skip < <(skips examples/acme/Plugins/)
  step "Lint all plugins and judge this shard" /usr/bin/time -v .lake/build/bin/mitos-gate accept-ci run "${skip[@]}" --shard "$1/$accept_shards" --jobs "$accept_jobs" "$out"
}

prove() {
  step "Every job before prove succeeded, and the lanes ran exactly when build selected some" jobs_succeeded
  step "The gate binary that the build job linked and checked" unpack_gate
  step "The evidence of every lane family that build selected" verify_selected
  step "Every suite has a row in the table of CI units" gate-bin/mitos-gate units check .
}

# --- dispatch ---------------------------------------------------------------------------------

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
    # The runners of the suites, the cheat cases and the plugins give each unit only its files once this
    # list is there. The runner lane has no checkout, only the inputs of runner-inputs.sh, and names the
    # command of the gate that its unit declares.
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
