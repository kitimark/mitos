#!/usr/bin/env bash
#   ci-lane.sh rules     Lean-free rule and script tests. They need no build, so they report even when the build is red.
#   ci-lane.sh build     Compile the gate and core's spec once, check the gate binary, pack the tree for the
#                        lanes and prove (and, in main-cache.yml, for main's cache).
#   ci-lane.sh <lane>    One lane of the `lane` matrix, on the tree that the build job packed.
#   ci-lane.sh --lanes   The lane names, one per line. ci.yml's matrix lists the same names (ci-lane.test.sh).
set -euo pipefail
cd "$(dirname "$0")/../.."

targets=(mitos-gate mitos-lint-test mitos-ordinary-test
  +MitosGate.OwnerReview.Fixtures +MitosGate.ReviewAdmission.Fixtures +MitosGate.Land.Fifo.Fixtures)
gate_test_shards=3
cheat_shards=3

lanes() { printf '%s\n' core eval gate-tests-{0..2} cheat-shard-{0..2} accept; }
step() { printf '::group::%s\n' "$1"; shift; ( "$@" ); printf '::endgroup::\n'; }
need_shellcheck() { command -v shellcheck >/dev/null 2>&1 || { sudo apt-get update -q && sudo apt-get install -y -q shellcheck; }; }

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
}

handover_is_complete() { lake build --no-build "${targets[@]}"; }

runlog() {
  if [ "$EVENT_NAME" = pull_request ]; then
    local base dir
    base=$(git merge-base "origin/$BASE_REF" HEAD)
    dir="$RUNNER_TEMP/runlog-base"
    rm -rf "$dir" && mkdir -p "$dir/ops/runs"
    if git cat-file -e "$base:ops/runs" 2>/dev/null; then
      git archive "$base" ops/runs | tar -x -C "$dir"
    fi
    lake exe mitos-gate runlog --base "$dir/ops/runs" --head ops/runs
  else
    lake exe mitos-gate runlog --head ops/runs
  fi
}

diff_runner() {
  lake --dir eval/diff build
  eval/diff/check-pins.sh
  eval/diff/selftest.sh
  local status=0
  lake --dir eval/diff exe mitos-diff eval/diff > "$RUNNER_TEMP/diff.md" || status=$?
  { echo '### Differential run (go.mod, vendored outputs)'; cat "$RUNNER_TEMP/diff.md"; } >> "${GITHUB_STEP_SUMMARY:-/dev/null}"
  case $status in
    0) ;;
    1) echo "::warning::untriaged mismatch or stale line in eval/diff/triage.tsv; the nightly diff job fails on it" ;;
    *) cat "$RUNNER_TEMP/diff.md"; echo "::error::mitos-diff could not read eval/diff (exit $status)"; return "$status" ;;
  esac
}

mutants_prepare() {
  lake --dir eval/mutants build
  python3 -I - "$RUNNER_TEMP/mutants" <<'PYMEM'
import resource
import subprocess
import sys
import time

start = time.monotonic()
status = subprocess.call(["lake", "--dir", "eval/mutants", "exe", "mitos-mutants", "--prepare", sys.argv[1]])
print(f"prepare resources: {time.monotonic() - start:.2f}s, peak RSS of the largest single process {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} KiB (not the tree total)", flush=True)
sys.exit(status if status >= 0 else 128 - status)
PYMEM
}

scorecard() {
  lake --dir eval/score build
  mkdir -p "$out"
  : > "$out/scorecard.md"
  for f in eval/fixtures/*/; do
    lake --dir eval/score exe mitos-score "${f%/}" >> "$out/scorecard.md"
    echo >> "$out/scorecard.md"
  done
  cat "$out/scorecard.md"
  cat "$out/scorecard.md" >> "${GITHUB_STEP_SUMMARY:-/dev/null}"
}

cheat_run() {
  rm -rf .lake/cheats
  mkdir -p .lake/cheats
  local status=0
  .lake/build/bin/mitos-gate cheats --jobs 4 --timeout 600 --shard "$1/$cheat_shards" \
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

# --- the jobs and lanes: flat lists of steps (ci-lane.test.sh pins them) ----------------------

rules() {
  step "Neutral skill tree matches the roster" python3 .agents/scripts/agents-skills.py check
  step "pr-state.sh, watch-github.sh and the files they source run gh only as gh api, and never name GraphQL" .claude/scripts/gh-api-rest.test.sh
  need_shellcheck
  step "hook-state.sh and origin-repo.sh name bash with a shebang" .claude/scripts/sourced-bash.test.sh
  step "Every plan row that links an issue has a task file with a design, or is listed as pending" .claude/scripts/plan-tasks.test.sh
  step "The pre-PR check reports each kind on its replayed past finding and stays quiet on the near miss" .claude/scripts/pre-pr-check.test.sh
  step "Vendor checks reject changed bytes, imports and unsafe metadata" .github/scripts/vendor-provenance.test.sh
  step "Changed vendor bytes match their pinned upstream revision" .github/scripts/vendor-provenance.sh --if-changed
  step "A never-started jobless run does not fail cancel-superseded" .github/scripts/cancel-superseded.test.sh
  step "Only main-cache.yml saves the Lean tree, on main, and every lane takes this run's tree" .github/scripts/cache-key.test.sh
  step "The Lean bump script keeps Mathlib on the candidate toolchain" .github/scripts/bump-lean.test.sh
  step "The cheat corpus is partitioned across the shard lanes" .github/scripts/cheat-shard.test.sh
  step "Every check is in a lane, in order, and no lane hides a failure" .github/scripts/ci-lane.test.sh
  step "The spec-label check fails closed" .github/scripts/ci-trust.test.sh
  step "No tracked file lies under a .lake directory" .github/scripts/no-tracked-lake.sh
  step "A force-added file under .lake fails that check" .github/scripts/no-tracked-lake.test.sh
}

build() {
  step "Build the gate, its test executables and fixtures" lake build "${targets[@]}"
  step "The gate binary does not need the toolchain at runtime" standalone_gate
  step "Pack .lake and core/.lake into one file" pack_tree
}

core() {
  step "Read main protection with the administration reader" .github/scripts/land-protection.test.sh
  step "Retired Land writers have no executable path" .github/scripts/land-retirement.test.sh
  step "Witness and write commit statuses against an isolated API" .github/scripts/record-write.test.sh
  step "Every app token is narrowed in trusted" .github/scripts/app-token.test.sh
  step "Acceptance discovers the committed records and checks each plugin against its model" .github/scripts/accept-plugins.test.sh
  step "Nightly baselines select only this repository's main nightly and fail on API errors" .github/scripts/nightly-baseline.test.sh
  step "Gate suite execution records require complete current-tree coverage" python3 -I .github/scripts/gate-tests.test.py
  step "Run-log day files match the base, one record per (task, role, attempt)" runlog
  step "Import rule (core imports Init, Std, Mitos.*; the spec never imports implementations)" lake exe mitos-gate imports
  step "statements.lock matches the compiled core" lake exe mitos-gate lock --check
  step "Core has no sorry and only standard axioms (sandboxed kernel replay)" bash -c 'cd core && lake check'
  step "Core implementation proves the approved Challenge" bash -c 'cd core && lake comparator --paranoid'
  step "Model lint allowlist accepts and rejects each command kind" lake exe mitos-lint-test
  step "The runner boundary script refuses what it must" .github/scripts/run-boundary.test.sh
  step "run/ requires only core, and it builds with examples/ moved aside" .github/scripts/run-boundary.sh
  step "The run/ scaffold answers as a stub" run/test.sh
}

eval_lane() {
  step "Judged files pass gate 1 before any build" .github/scripts/accept-plugins.sh --lint-only
  step "Example workspace builds" bash -c 'cd examples/acme && lake build'
  step "The go.mod differential runner builds, its pins and selftest pass, and its report is in the summary" diff_runner
  step "Every mutant case prepares as its manifest says, and a case claims every Challenge theorem" mutants_prepare
  step "Scorecard on every fixture (precision and recall per edge type against hand labels)" scorecard
}

gate_tests() {
  need_shellcheck
  step "Gate suite shard $1 of $gate_test_shards" python3 -I .github/scripts/gate-tests.py run --shard "$1/$gate_test_shards" --out "$out"
}

cheat_shard() {
  step "Cheat shard $1 of $cheat_shards" cheat_run "$1"
}

accept() {
  step "Lint all committed records" .github/scripts/accept-plugins.sh --lint-only
  step "Every record is accepted, and the gate writes the committed record" .github/scripts/accept-plugins.sh --record
}

# --- dispatch ---------------------------------------------------------------------------------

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
      cheat-shard-*) cheat_shard "${lane#cheat-shard-}" ;;
      accept) accept ;;
      *) usage ;;
    esac ;;
esac
