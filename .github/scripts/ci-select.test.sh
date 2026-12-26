#!/usr/bin/env bash
# Lean-free test of the shell around the lane selector: select, project, the compiled-code check of the
# selector, and prove. A stub `lean` and a stub gate binary stand in for the selector
# (CiSelect.lean's theorems and #guard fixtures pin its table) and for prove's evidence checks.
set -euo pipefail
here=$(cd "$(dirname "$0")/../.." && pwd)
fail() { printf 'FAIL %s\n' "$*" >&2; exit 1; }
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
all=$(bash "$here/.github/scripts/ci-lane.sh" --lanes | jq -Rnc '[inputs]')
pr_inventory=$(bash "$here/.github/scripts/ci-lane.sh" --pr-lanes | jq -Rnc '[inputs]')
export ACCEPT_FIXTURE=$(jq -c '[.[] | select(startswith("accept-"))]' <<< "$pr_inventory")
export ACCEPT_COUNT=$(jq length <<< "$ACCEPT_FIXTURE")
pr=$pr_inventory
expect() { [ "$2" = "$3" ] || fail "$1: got $2, expected $3"; }

# A repository whose HEAD is a merge commit, as actions/checkout gives a pull request.
repo() {
  rm -rf "$work/r" && mkdir -p "$work/r/.github/scripts" "$work/r/gate/MitosGate/Workflow" "$work/r/docs"
  cp "$here/.github/scripts/ci-lane.sh" "$work/r/.github/scripts/"
  cd "$work/r" && git init -q -b main && git config user.email t@t && git config user.name t
  [ "$1" = no-selector ] || echo '-- selector of the base' > gate/MitosGate/Workflow/CiSelect.lean
  echo base-tc > lean-toolchain && echo a > docs/x.md && echo same > docs/r1.md && git add -A && git commit -qm base && git checkout -qb pr
  echo pr-tc > lean-toolchain && echo b >> docs/x.md && echo c > 'docs/::error::boom' && git mv docs/r1.md docs/r2.md &&
    { [ "$1" = no-selector ] || echo '-- selector of the pull request' > gate/MitosGate/Workflow/CiSelect.lean; } &&
    git add -A && git commit -qm pr && git checkout -q main && git merge -q --no-ff --no-edit pr
}
# A stub for `lean -DwarningAsError=true --run CiSelect.lean VERB INPUT RESULT ARG...`: it records the
# toolchain file, the first line of CiSelect.lean and the input list it sees, may print NOISE on stdout,
# writes RESULT (printf %b) to the result file unless told not to, and exits EXIT.
stub_lean() {  # RESULT NOISE EXIT [nofile]
  mkdir -p "$work/bin" "$work/tmp"
  {
    printf '#!/bin/sh\n[ "$1" = -DwarningAsError=true ] || exit 99\ncat lean-toolchain > %q\nhead -n 1 CiSelect.lean > %q\ncat "$5" > %q\n' \
      "$work/seen" "$work/seen-table" "$work/seen-input"
    [ -z "$2" ] || printf 'printf "%%s\\n" %q\n' "$2"
    [ "${4:-}" = nofile ] || printf 'printf "%%b" %q > "$6"\n' "$1"
    printf 'exit %s\n' "$3"
  } > "$work/bin/lean"
  chmod +x "$work/bin/lean"
}
select_with() {  # EVENT RESULT NOISE EXIT [nofile]: the job output `lanes`
  stub_lean "$2" "$3" "$4" "${5:-}"
  : > "$work/out"
  PATH="$work/bin:$PATH" RUNNER_TEMP="$work/tmp" GITHUB_OUTPUT="$work/out" GITHUB_EVENT_NAME=$1 \
    bash .github/scripts/ci-lane.sh select > "$work/log" 2>&1
  sed -n 's/^lanes=//p' "$work/out"
}

repo with-selector
expect "the selector's choice is the output" "$(select_with pull_request '[]' '' 0)" '[]'
expect "the two eval lanes are kept" "$(select_with pull_request '["eval","eval-1"]\n' '' 0)" '["eval","eval-1"]'
for bad in '["eval"]' '["eval-1"]' '["eval-1","eval-2"]' '["eval","eval-1","eval-2"]' '["eval","eval"]' '["eval","eval-1","eval-1"]'; do
  expect "a partial, retired or repeated eval lane selects every lane" "$(select_with pull_request "$bad" '' 0)" "$pr"
done
expect "the whole test set is kept, in any order" "$(select_with pull_request '["run-tests-0","lean-tests-3","core","lean-tests-0","lean-tests-2","lean-tests-1"]' '' 0)" \
  '["run-tests-0","lean-tests-3","core","lean-tests-0","lean-tests-2","lean-tests-1"]'
expect "the selector runs under the base commit's toolchain, outside the checkout" "$(cat "$work/seen")" base-tc
expect "and it is the base commit's table, not the one the pull request edits" "$(cat "$work/seen-table")" '-- selector of the base'
expect "the changed paths are NUL-terminated (a path may hold a newline)" \
  "$(tr -cd '\0' < "$work/seen-input" | wc -c)" "$(git diff-tree -r --no-renames --name-only HEAD^1 HEAD | wc -l)"
expect "a rename lists the old path and the new one, not only the new one" \
  "$(tr '\0' '\n' < "$work/seen-input" | grep -cxE 'docs/r[12]\.md')" 2
expect "no changed path reaches the log or the output (a path may be spelled as a workflow command)" \
  "$(select_with pull_request '[]' '' 0 >/dev/null; grep -c 'boom' "$work/log" "$work/out" | tr '\n' ' ')" \
  "$work/log:0 $work/out:0 "
for bad in '["core","core"]' '["lean-tests-0"]' '["run-tests-0"]' '["lean-tests-0","run-tests-0"]' \
  '["lean-tests-0","lean-tests-1","lean-tests-2","run-tests-0"]' \
  '["lean-tests-0","lean-tests-1","lean-tests-2","lean-tests-3","run-tests-0","run-tests-0"]' \
  '["lean-tests-0","lean-tests-1","lean-tests-2","lean-tests-3","lean-tests-4","run-tests-0"]'; do
  expect "an incomplete or repeated test set selects every lane" "$(select_with pull_request "$bad" '' 0)" "$pr"
done
impl_with() { select_with "$@" > /dev/null; sed -n 's/^impl_changed=//p' "$work/out"; }
expect "no mutant job without a core/Mitos/Impl change" "$(impl_with pull_request '[]' '' 0)" false
expect "nor when the selector fails after the paths were read" "$(impl_with pull_request '[]' '' 1)" false
expect "a push asks for no paths, so the output stays true" "$(impl_with push '[]' '' 0)" true
expect "a push runs every lane" "$(select_with push '[]' '' 0)" "$all"
expect "manual dispatch runs the serial control" "$(select_with workflow_dispatch '[]' '' 0)" "$all"
expect "all PR workers" "$(select_with pull_request "$ACCEPT_FIXTURE" '' 0)" "$ACCEPT_FIXTURE"
for bad in '["accept"]' '["accept-256"]' '["accept-0","accept"]' '["accept-1"]' '["accept-0","accept-1","accept"]' '["accept-0","accept-0"]'; do
  expect "retired, repeated or serial worker selects the complete PR inventory" "$(select_with pull_request "$bad" '' 0)" "$pr"
done
expect "a failing selector runs every lane" "$(select_with pull_request '[]' '' 1)" "$pr"
expect "an unknown lane runs every lane" "$(select_with pull_request '["core","bogus"]' '' 0)" "$pr"
expect "output that is not a list runs every lane" "$(select_with pull_request '{"lanes":[]}' '' 0)" "$pr"
expect "an object of lane names runs every lane" "$(select_with pull_request '{"a":"core"}' '' 0)" "$pr"
expect "a nested list runs every lane" "$(select_with pull_request '[["core"]]' '' 0)" "$pr"
expect "two lists run every lane" "$(select_with pull_request '[]\n[]' '' 0)" "$pr"
expect "an empty result runs every lane" "$(select_with pull_request '' '' 0)" "$pr"
expect "no result file runs every lane" "$(select_with pull_request '[]' '' 0 nofile)" "$pr"
# Lean prints its warnings and #eval lines on stdout, where an old CLI wrote its answer. A message
# makes the call fail whatever the file holds, so the answer is the fallback, not a mangled list.
expect "a Lean message on stdout runs every lane" \
  "$(select_with pull_request '[]' 'CiSelect.lean:1:8: warning: declaration uses `sorry`' 0)" "$pr"
expect "the message is shown, indented" "$(grep -c '^    | CiSelect.lean:1:8: warning' "$work/log")" 1
expect "a message that is a workflow command runs every lane" "$(select_with pull_request '[]' '::error::injected' 0)" "$pr"
expect "and none of its lines starts with :: in the log" "$(grep -c '^::error' "$work/log" || true)" 0
repo no-selector
expect "a base without the selector (the bootstrap) runs every lane" "$(select_with pull_request '[]' '' 0)" "$pr"
mkdir -p core/Mitos/Impl/Sub && echo x > core/Mitos/Impl/Sub/A.lean && echo x > core/Mitos/Impl/note.md
git add -A && git commit -qm impl
expect "a change to a core/Mitos/Impl file starts the mutant job" "$(impl_with pull_request '[]' '' 0)" true
git rm -q core/Mitos/Impl/Sub/A.lean && git commit -qm rm && git commit -q --allow-empty -m none && echo y > core/Mitos/Impl/note.md && git commit -qam note
expect "but not a file there that is not Lean" "$(impl_with pull_request '[]' '' 0)" false
printf 'ok   ci-lane.sh select fails closed\n'

# banned exits 0 when the file holds a source of compiled code that differs from its kernel definition,
# an import, or a # command but #guard (#eval prints, #print and #reduce run code at elaboration, #exit
# ends the file): `lean --run` runs compiled code, which the theorems and #guards do not check.
banned() {
  {
    grep -nE '(^|[^A-Za-z_])(implemented_by|extern|export|csimp|init|builtin_init|initialize|builtin_initialize|partial|unsafe|opaque|axiom|sorry|admit|native|native_decide|macro|macro_rules|syntax|elab|elab_rules|notation|infix|infixl|infixr|prefix|postfix|attribute|run_cmd|run_meta|run_elab|simproc|declare_syntax_cat)([^A-Za-z_]|$)|@\[|^(public )?import ' "$1" || true
    { grep -noE '#[a-z_]+' "$1" || true; } | { grep -vxE '[0-9]+:#guard' || true; }
  } | grep -q .
}
n=0
for bad in '@[implemented_by f] def g := 1' 'unsafe def g := 1' 'partial def g := 1' 'initialize r : IO.Ref Nat ← IO.mkRef 0' \
    'run_cmd pure ()' 'import Lean' 'macro "m" : term => `(1)' 'axiom a : False' 'theorem t : True := by native_decide' \
    'theorem t : True := by admit' 'theorem t : 1 = 1 := by decide +native' '#eval IO.println "x"' \
    'attribute [macro_inline] f' 'local infixl:65 " +++ " => f' 'prefix:max "!" => f' 'postfix:max "!" => f' \
    'notation "x" => 1' '#print axioms f' '#guard true #eval 1' '#reduce 1' '#exit' '#synth Inhabited Nat' '@[inline] def g := 1' '@[simp] theorem t : True := trivial'; do
  printf '%s\n' "$bad" > "$work/bad.lean"
  banned "$work/bad.lean" || fail "the compiled-code check misses: $bad"
  n=$((n + 1))
done
# Every refused word, alone, so that a word dropped from the pattern is found.
for word in implemented_by extern export csimp init builtin_init initialize builtin_initialize partial unsafe opaque axiom \
    sorry admit native native_decide macro macro_rules syntax elab elab_rules notation infix infixl infixr prefix postfix \
    attribute run_cmd run_meta run_elab simproc declare_syntax_cat; do
  printf 'def f := %s 1\n' "$word" > "$work/bad.lean"
  banned "$work/bad.lean" || fail "the compiled-code check misses the word: $word"
  n=$((n + 1))
done
for fine in '#guard select ciLanes [] == ciLanes' 'def hasSuffix (ext f : String) : Bool := ext.toList.reverse.isPrefixOf f.toList.reverse' \
    'theorem select_nil : select lanes [] = lanes := by simp [select, needed]'; do
  printf '%s\n' "$fine" > "$work/fine.lean"
  ! banned "$work/fine.lean" || fail "the compiled-code check refuses a line that CiSelect.lean may hold: $fine"
done
[ -f "$here/gate/MitosGate/Workflow/CiSelect.lean" ] || fail "no CiSelect.lean to check"
! banned "$here/gate/MitosGate/Workflow/CiSelect.lean" || fail "CiSelect.lean holds a source of compiled code that differs from the kernel definition"
printf 'ok   CiSelect.lean holds no refused construct and no import (self-test: %d bad lines caught)\n' "$n"

repo with-selector
sed -n '/^selector=/p; /^classify() {/,/^}/p; /^project() {/,/^}/p' "$here/.github/scripts/ci-lane.sh" > "$work/proj.sh"
mkdir -p docs && echo y > docs/y.md && echo '-- selector of the head' > gate/MitosGate/Workflow/CiSelect.lean && git add -A && git commit -qm y
project_with() {  # EVENT DROP-LIST(printf %b) NOISE EXIT [nofile]: deleted, kept, or fail (the file stays)
  stub_lean "$2" "$3" "$4" "${5:-}"
  git checkout -q -- docs/y.md
  if PATH="$work/bin:$PATH" RUNNER_TEMP="$work/tmp" GITHUB_EVENT_NAME=$1 \
    bash -c 'set -euo pipefail; source "$1"; project eval' _ "$work/proj.sh" > /dev/null 2>&1
  then if [ -e docs/y.md ]; then echo kept; else echo deleted; fi
  else if [ -e docs/y.md ]; then echo fail; else echo fail-and-deleted; fi
  fi
}
expect "project deletes the files the drop list names" "$(project_with pull_request 'docs/y.md\0' '' 0)" deleted
expect "and the list comes from the table of the tree it projects, not of its base" "$(cat "$work/seen-table")" '-- selector of the head'
expect "project deletes nothing off a pull request" "$(project_with push 'docs/y.md\0' '' 0)" kept
expect "project deletes nothing, and fails, when the selector fails" "$(project_with pull_request 'docs/y.md\0' '' 1)" fail
expect "project deletes nothing, and fails, when the selector writes no list" "$(project_with pull_request 'docs/y.md\0' '' 0 nofile)" fail
expect "an empty drop list deletes nothing" "$(project_with pull_request '' '' 0)" kept
expect "project deletes nothing, and fails, when Lean prints a message" \
  "$(project_with pull_request 'docs/y.md\0' 'CiSelect.lean:1:0: warning: declaration uses `sorry`' 0)" fail
# #783: a gate-tests suite ran .claude/hooks/pr-state.test.sh from the working tree, and no row named it.
# Projection makes such a suite fail on the PR that adds it. The stub's list is what the real table
# drops for gate-tests-0 (a #guard of CiSelect.lean holds the same files).
mkdir -p .claude/hooks gate && printf 'exit 0\n' > .claude/hooks/pr-state.test.sh && echo hook > .claude/hooks/pr-state.sh
printf '#!/usr/bin/env bash\nset -eu\nroot=$(cd "$(dirname "$0")/.." && pwd)\nbash "$root/.claude/hooks/pr-state.test.sh"\n' > gate/provenance-hook-test.sh
git add -A && git commit -qm '783'
suite_result() {  # EVENT: whether the suite passes after project gate-tests-0
  stub_lean '.claude/hooks/pr-state.sh\0.claude/hooks/pr-state.test.sh\0' '' 0
  git checkout -q -- .claude gate
  PATH="$work/bin:$PATH" RUNNER_TEMP="$work/tmp" GITHUB_EVENT_NAME=$1 \
    bash -c 'set -euo pipefail; source "$1"; project gate-tests-0' _ "$work/proj.sh" > /dev/null 2>&1 || true
  if bash gate/provenance-hook-test.sh > /dev/null 2>&1; then echo passes; else echo fails; fi
}
expect "the #783 suite passes without projection (push)" "$(suite_result push)" passes
expect "the #783 suite fails once projection deletes the hook's test (pull request)" "$(suite_result pull_request)" fails
printf 'ok   ci-lane.sh project deletes only on a pull request and fails closed\n'

# Build-free transport test. These are canned responses for the fixtures below.
# prove.test.py runs the same adapter with the compiled planner and checker.
export ALL_FIXTURE="$all" PR_FIXTURE="$pr_inventory"
stub_gate() {
  cat > "$1" <<'STUB'
#!/bin/sh
set -eu
if [ "$1" = workflow ]; then
  [ "$2" = evidence ] && [ "$4" = "$RULES" ] && [ "$5" = "$BUILD" ] &&
    [ "$6" = "$LANES" ] && [ "$7" = "$SELECTED" ] || exit 1
  [ "$3" != "${STUB_FAIL:-}" ] || exit 1
  case "$SELECTED" in
    "$PR_FIXTURE") want='gate-tests lean-tests run-tests cheat-shard accept' ;;
    "$ACCEPT_FIXTURE") want=accept ;;
    "$ALL_FIXTURE") want='gate-tests lean-tests run-tests cheat-shard' ;;
    '["lean-tests-0","lean-tests-1","lean-tests-2","lean-tests-3","run-tests-0"]') want='lean-tests run-tests' ;;
    '["gate-tests-0"]') want=gate-tests ;;
    '["cheat-shard-0","cheat-shard-1","cheat-shard-2"]') want=cheat-shard ;;
    '["core"]'|'["eval","eval-1"]'|'[]'|'[ ]') want='' ;;
    *) exit 1 ;;
  esac
  mode=$3
  [ "$8" = --accept-shards ] && [ "$9" = "$ACCEPT_COUNT" ] || exit 1
  shift 9
  case "$mode" in
    plan)
      [ "$#" = 0 ] || exit 1
      [ -n "${EMPTY_PLAN:-}" ] || printf '%s\n' $want ;;
    confirm) [ "$*" = "$want" ] || exit 1 ;;
    *) exit 1 ;;
  esac
  exit 0
fi
echo "$*" >> calls
[ "$1" != "${STUB_FAIL:-}" ] || exit 1
[ "${4:-}" != "${FAIL_PREFIX:-none}" ] || exit 1
case "$1 $2" in "cheats aggregate") [ -n "${NO_MERGED:-}" ] || { mkdir -p merged; : > merged/x.log; } ;; esac
STUB
  chmod +x "$1"
}

# verifies <build result> <lane result> [<family>...]: the calls that verify the records of these families, by default
# all of a push. This is the one place that says what prove hands to each verifier.
verifies() {
  local build=$1 lane=$2 f
  shift 2
  for f in ${*:-gate-tests lean-tests run-tests cheat-shard}; do
    case $f in
      gate-tests) echo "suites verify --native --job lane=$lane --shards 1 gate-test-logs/gate-tests-0" ;;
      lean-tests) echo "suites verify --prefix lean-tests --job lane=$lane --shards 4$([ -z "${SKIP:-}" ] || printf " --skip %s" $SKIP)$(printf ' lean-test-logs/lean-tests-%s' 0 1 2 3)" ;;
      run-tests) echo "suites verify --prefix run-tests --job lane=$lane --shards 1 run-test-logs/run-tests-0" ;;
      cheat-shard) echo "cheats aggregate --checks $build --shards $lane --merged merged$(printf ' shards/cheat-shard-%s' 0 1 2)" ;;
    esac
  done
}

mkdir -p "$work/p/gate-bin" && cd "$work/p"
stub_gate gate-bin/mitos-gate
sed -n '/^gate_test_shards=/p; /^lean_test_shards=/p; /^cheat_shards=/p; /^accept_shards=/p; /^skips() {/,/^}/p; /^skipped() {/,/^}/p; /^not_run() {/p; /^selected_lanes() {/,/^}/p; /^jobs_succeeded() {/,/^}/p;
  /^shard_dirs() {/,/^}/p; /^verify_selected() {/,/^}/p' "$here/.github/scripts/ci-lane.sh" > funcs.sh
prove_with() {
  : > calls && rm -rf merged
  if RULES=${RULES_V-success} BUILD=${BUILD_V-success} LANES=$1 SELECTED=$2 NO_MERGED=${3:-} bash -c \
    'set -euo pipefail; [ "$SELECTED" != "<unset>" ] || unset SELECTED; source ./funcs.sh; ( jobs_succeeded ); ( verify_selected )' > /dev/null 2>&1
  then echo "pass $(wc -l < calls)"; else echo "fail"; fi
}
# Both inventories must remain valid even when only one is deployed for PRs.
for valid in '["accept"]' "$ACCEPT_FIXTURE"; do
  expect "valid acceptance selection" "$(bash -c 'source ./funcs.sh; selected_lanes' <<< "$valid")" "$valid"
done
for bad in '["accept-256"]' '["accept-0","accept"]' '["accept-1"]' '["accept-0","accept-1","accept"]' '["accept-0","accept-0"]' '["accept","accept"]'; do
  expect "an invalid acceptance selection fails before the gate" \
    "$(bash -c 'source ./funcs.sh; selected_lanes' <<< "$bad" >/dev/null && echo pass || echo fail)" fail
done
expect "jobs_succeeded refuses an unset selection before unpacking the gate" \
  "$(env -u SELECTED RULES=success BUILD=success LANES=skipped bash -c 'set -euo pipefail; source ./funcs.sh; jobs_succeeded' > /dev/null 2>&1 && echo pass || echo fail)" fail
expect "no lane selected and none ran" "$(prove_with skipped '[]')" "pass 0"
expect "no lane selected but the lane job ran" "$(prove_with success '[]')" "fail"
expect "a selected lane was skipped" "$(prove_with skipped '["core"]')" "fail"
expect "every lane: gate-tests, lean-tests, run-tests and cheats are verified" "$(prove_with success "$all")" "pass 4"
expect "the suite records are verified over every shard before cheat aggregation" "$(cat calls)" "$(verifies success success)"
skip='eval/cheats/d gate-test/A.lean examples/acme/Plugins/C.lean tools/B.lean'
expect "the units that the run skipped are handed over, each to the verifier of its family" \
  "$(SKIP=$skip RUNNER_TEMP=/tmp/ci prove_with success "$pr_inventory" > /dev/null && grep -E 'prefix|aggregate|accept-ci' calls)" \
  "$(SKIP='gate-test/A.lean tools/B.lean' verifies success success lean-tests run-tests)"$'\n'"$(verifies success success cheat-shard | sed 's|aggregate|& --skip eval/cheats/d|')"$'\n'"accept-ci verify --skip examples/acme/Plugins/C.lean --shards $ACCEPT_COUNT success /tmp/ci/accept-logs"
expect "the run/ suites need no record when their unit is skipped" \
  "$(SKIP='check/run' prove_with success '["lean-tests-0","lean-tests-1","lean-tests-2","lean-tests-3","run-tests-0"]' && cat calls)" \
  "pass 1"$'\n'"$(verifies success success lean-tests)"
expect "nor do the native suites" "$(SKIP='check/gate-tests' prove_with success "$all" && ! grep native calls)" "pass 3"
expect "their record is still required when the lane failed, too" "$(SKIP='check/gate-tests' prove_with failure "$all")" fail
expect "a unit with a longer name does not stand for them" \
  "$(SKIP='check/run-boundary' prove_with success '["lean-tests-0","lean-tests-1","lean-tests-2","lean-tests-3","run-tests-0"]')" "pass 2"
expect "their record is still required when the lane failed" \
  "$(SKIP='check/run' prove_with failure '["lean-tests-0","lean-tests-1","lean-tests-2","lean-tests-3","run-tests-0"]')" fail
pair='["lean-tests-0","lean-tests-1","lean-tests-2","lean-tests-3","run-tests-0"]'
expect "complete PR verifies every family including acceptance" "$(RUNNER_TEMP=/tmp/ci prove_with success "$pr_inventory")" "pass 5"
expect "acceptance checks the real job result and reads the downloaded manifest" "$(tail -1 calls)" "accept-ci verify --shards $ACCEPT_COUNT success /tmp/ci/accept-logs"
expect "failed acceptance verification stops prove" "$(STUB_FAIL=accept-ci RUNNER_TEMP=/tmp/ci prove_with success "$pr_inventory")" fail
expect "both inventories are required together" "$(prove_with success "$pair")" "pass 2"
for prefix in lean-tests run-tests; do
  expect "a failed $prefix verification fails prove" "$(FAIL_PREFIX=$prefix prove_with success "$pair")" fail
done
for bad in '["core","core"]' '["lean-tests-0"]' '["run-tests-0"]' '["lean-tests-0","run-tests-0"]' \
  '["lean-tests-0","lean-tests-1","lean-tests-2","run-tests-0"]' \
  '["lean-tests-0","lean-tests-1","lean-tests-2","lean-tests-3","run-tests-0","run-tests-0"]' \
  '["lean-tests-0","lean-tests-1","lean-tests-2","lean-tests-3","run-tests-1"]' \
  '["lean-tests-0","lean-tests-1","lean-tests-2","lean-tests-3","run-tests-0","run-tests-1"]' \
  '["lean-tests-0","lean-tests-1","lean-tests-2","lean-tests-4","run-tests-0"]'; do
  expect "prove rejects a partial or repeated test pair" "$(prove_with success "$bad")" fail
done
expect "the eval lanes need matrix success only" "$(prove_with success '["eval","eval-1"]')" "pass 0"
expect "a failed eval job blocks prove" "$(prove_with failure '["eval","eval-1"]')" fail
for bad in '["eval"]' '["eval-1"]' '["eval","eval-1","eval-2"]' '["eval","eval"]'; do
  expect "prove rejects a partial, retired or repeated eval lane" "$(prove_with success "$bad")" fail
done
expect "a complete gate-tests selection verifies every shard" "$(prove_with success '["gate-tests-0"]')" "pass 1"
expect "and it is called over every shard" "$(cat calls)" "$(verifies success success gate-tests)"
for bad in '["gate-tests-1"]' '["gate-tests-10"]' '["gate-tests"]' '["cheat-shard-0"]' '["core-0"]'; do
  expect "a partial group or unknown shard fails" "$(prove_with success "$bad")" fail
done
expect "even an empty plan cannot skip confirmation" "$(EMPTY_PLAN=1 prove_with success "$all")" fail
expect "a family prove does not know fails" "$(prove_with success '["new-lane-0"]')" "fail"
for bad in '' '{}' '[ ]' '[["core"]]' '[] []' 'null' '"core"' 'nope' '<unset>'; do
  expect "lane job ran, selection '$bad'" "$(prove_with success "$bad")" "fail"
done
for bad in '' '{}' '[["core"]]' '[] []' 'null' '"core"' 'nope' '<unset>'; do
  expect "lane job skipped, selection '$bad'" "$(prove_with skipped "$bad")" "fail"
done
expect "an empty list with spaces is the empty list" "$(prove_with skipped '[ ]')" "pass 0"
for status in failure cancelled skipped timed_out '' unknown Success; do
  expect "rules ended '$status'" "$(RULES_V=$status prove_with success "$all")" "fail"
  expect "build ended '$status'" "$(BUILD_V=$status prove_with success "$all")" "fail"
  [ "$status" = skipped ] || expect "a lane ended '$status'" "$(prove_with "$status" "$all")" "fail"
done
expect "a lane ended 'skipped' while every lane is selected" "$(prove_with skipped "$all")" "fail"
expect "every verify call gets the lane result and the aggregate both results, not a constant" \
  "$(: > calls; rm -rf merged; RULES=success LANES=cancelled BUILD=timed_out SELECTED=$all bash -c 'set -euo pipefail; source ./funcs.sh; ( verify_selected )' > /dev/null 2>&1; cat calls)" "$(verifies timed_out cancelled)"
expect "verify_selected needs the lane result" \
  "$(env -u LANES RULES=success SELECTED='["core"]' BUILD=success bash -c 'set -euo pipefail; source ./funcs.sh; ( verify_selected )' > /dev/null 2>&1 && echo pass || echo fail)" "fail"
expect "verify_selected needs the lane result when a family has evidence" \
  "$(env -u LANES RULES=success SELECTED='["gate-tests-0"]' BUILD=success bash -c 'set -euo pipefail; source ./funcs.sh; ( verify_selected )' > /dev/null 2>&1 && echo pass || echo fail)" "fail"
expect "failed planning stops even an empty selection" "$(STUB_FAIL=plan prove_with skipped '[]')" fail
for verb in plan confirm suites cheats; do
  expect "a failing $verb call fails the helper" \
    "$(STUB_FAIL=$verb prove_with success "$all")" "fail"
done
expect "cheat shards selected and the aggregate wrote no merged logs" "$(prove_with success '["cheat-shard-0","cheat-shard-1","cheat-shard-2"]' 1)" "fail"
expect "cheat shards selected and the aggregate wrote its merged logs" "$(prove_with success '["cheat-shard-0","cheat-shard-1","cheat-shard-2"]')" "pass 1"
printf 'ok   prove verifies each selected family and fails closed on a bad selection or a bad job result\n'

scratch() {
  cd "$work" && rm -rf "$work/e" && mkdir -p "$work/e/.github/scripts" "$work/e/stage/.lake/build/bin" "$work/e/tmp"
  cp "$here/.github/scripts/ci-lane.sh" "$work/e/.github/scripts/"
  stub_gate "$work/e/stage/.lake/build/bin/mitos-gate"
  chmod -x "$work/e/stage/.lake/build/bin/mitos-gate"
  tar -I zstd -cf "$work/e/tmp/lake-tree.tar.zst" -C "$work/e/stage" .lake/build/bin/mitos-gate
  cd "$work/e"
}
prove_run() {
  rm -rf calls merged
  local selection=(SELECTED="$all")
  [ -z "${NO_SELECTED:-}" ] || selection=()
  if env -u SELECTED RUNNER_TEMP="$work/e/tmp" RULES=success BUILD=success LANES=success "${selection[@]}" "$@" \
    bash .github/scripts/ci-lane.sh prove > "$work/e/log" 2>&1
  then echo pass; else echo fail; fi
}
scratch
expect "prove passes on a push with every lane selected, and verifies every family's evidence" "$(prove_run)" pass
expect "the calls, in order" "$(cat calls)" "$(verifies success success)
units check ."
for sel in '' '{}' '[["core"]]' '[] []' null nope; do
  expect "a selection '$sel' fails prove" "$(prove_run SELECTED="$sel")" fail
  expect "and nothing ran" "$(wc -l 2>/dev/null < calls || echo 0)" 0
done
expect "a selection that is not set fails prove" "$(NO_SELECTED=1 prove_run)" fail
expect "and nothing ran" "$(wc -l 2>/dev/null < calls || echo 0)" 0
expect "a selection of a retired eval lane fails prove" "$(prove_run SELECTED='["eval","eval-1","eval-2"]')" fail
expect "a selection of one eval lane fails prove" "$(prove_run SELECTED='["eval"]')" fail
expect "the eval selection passes prove" "$(prove_run SELECTED='["eval","eval-1"]')" pass
expect "and only the table of units was checked" "$(cat calls)" "units check ."
expect "an obsolete gate-tests shard fails" "$(prove_run SELECTED='["gate-tests-1"]')" fail
expect "a complete selection verifies every gate-tests shard" "$(prove_run SELECTED='["gate-tests-0"]')" pass
expect "and one suites verify ran, and the table of units was checked" "$(cat calls)" "$(verifies success success gate-tests)
units check ."
expect "no lane selected and the lane job skipped passes prove" "$(prove_run SELECTED='[]' LANES=skipped)" pass
expect "and only the table of units was checked" "$(cat calls)" "units check ."
expect "no lane selected but the lane job ran fails prove" "$(prove_run SELECTED='[]')" fail
expect "a selected lane that was skipped fails prove" "$(prove_run SELECTED='["core"]' LANES=skipped)" fail
expect "a lane that failed fails prove before anything runs" "$(prove_run LANES=failure)" fail
expect "and nothing ran" "$(wc -l 2>/dev/null < calls || echo 0)" 0
expect "a lane that was skipped fails prove" "$(prove_run LANES=skipped)" fail
expect "a build that failed fails prove" "$(prove_run BUILD=failure)" fail
expect "rules that failed fail prove" "$(prove_run RULES=failure)" fail
expect "a cancelled lane fails prove" "$(prove_run LANES=cancelled)" fail
expect "the PR worker requires verification" "$(prove_run SELECTED="$ACCEPT_FIXTURE")" pass
expect "acceptance is the only receipt" "$(cat calls)" \
"accept-ci verify --shards $ACCEPT_COUNT success $work/e/tmp/accept-logs
units check ."
expect "incomplete or unknown acceptance worker fails" "$(prove_run SELECTED='["accept-1"]')" fail
expect "a failed verification cannot pass" "$(prove_run STUB_FAIL=accept-ci SELECTED="$pr_inventory")" fail
expect "a failed suites verify fails prove" "$(prove_run STUB_FAIL=suites)" fail
expect "a failed corpus fails prove" "$(prove_run STUB_FAIL=cheats)" fail
expect "a suite with no row in the table of units fails prove" "$(prove_run STUB_FAIL=units)" fail
expect "also when no lane is selected" "$(prove_run STUB_FAIL=units SELECTED='[]' LANES=skipped)" fail
expect "an aggregate that wrote no merged logs fails prove" "$(prove_run NO_MERGED=1)" fail
rm -f "$work/e/tmp/lake-tree.tar.zst"
expect "a run without the build job's tree fails prove" "$(prove_run)" fail
printf 'ok   ci-lane.sh prove verifies what build selected and fails closed\n'

