#!/usr/bin/env bash
# Lean-free test of ci-lane.sh. It runs the jobs and lanes of the real script with a stub for each command
# that they start, so it holds no copy of the script's text, and a harmless edit needs no change here.
# ci-select.test.sh does the same for select, project and prove. mitos-gate workflow ci-shape checks ci.yml.
#
# - A job or lane passes when its commands pass, and fails when any one of them fails.
# - Each lane that the script can run is listed, and runs something that no other lane runs.
# - The checks that accept a plugin run (`must`), and a lane that lints the plugins does that first. Outside the
#   sandbox, no Lake call builds a plugin.
# - The lanes of `lake test`, of the plugins, of the cheat cases and of the mutant suites leave out the units that
#   units-report.sh chose. A check that is one unit starts exactly when that unit is not one of them (`skips`).
# - On a pull request, a job or lane first deletes the files that it does not read, so a new read of one fails.
# - Nothing runs without LAKE_NO_CACHE=1, and only the gate is built before the tree is packed.
# - Every Lake build passes --wfail.
#
# With an argument (a copy of the repository root) it checks that copy. With none it checks this
# repository, the runner's input archive, and then that each change below is refused.
set -euo pipefail
here=$(cd "$(dirname "$0")/../.." && pwd)
fail() { printf 'FAIL %s\n' "$*" >&2; exit 1; }
scratch=$(mktemp -d); trap 'rm -rf "$scratch"' EXIT
work=$scratch/live

# The checks that accept a plugin, with the lane that runs each. In prove the cheat cases and a pull
# request's judgments also have to show their records. The others have only the result of their lane.
must='core|mitos-gate core --paranoid
core|mitos-gate imports
kernel|lake check
eval-1|lake --dir cli test
eval-1|lake --dir cli/proofs build --wfail
cheat-shard-0|mitos-gate cheats
eval-1|--jobs 2 --skip eval/mutants/MutantsTest/Suite/A.lean --record-dir
lean-tests-0|--shard 0/4 --skip gate-test/A.lean --skip tools/B.lean --record-dir
accept-0|accept-ci run --skip examples/acme/Plugins/C.lean --shard
cheat-shard-0|--shard 0/3 --skip eval/cheats/d
run-tests-0|lake --dir run test
accept-0|mitos-gate accept-ci run
accept|mitos-gate accept --all --judge'

# A stub adds its call to $CALLS, and call number $FAIL_AT fails. `units run` runs the command it is given.
cat > "$scratch/stub" <<'STUB'
#!/bin/bash
call="${0#"$ROOT"/} $*"
echo "${call//"$ROOT"/}" >> "$CALLS"
[ "${LAKE_NO_CACHE:-}" = 1 ] || { echo "$*" >> "$CALLS.cache"; exit 1; }
mapfile -t calls < "$CALLS"
[ "${#calls[@]}" != "$FAIL_AT" ] || exit 1
case "${0##*/} $*" in
  "lean "*) : > "$6" ;;
  "mitos-gate units run "*) shift 3; exec "$@" ;;
  "mitos-gate cheats "*) echo case > .lake/cheats/shard-cases ;;
esac
STUB
chmod +x "$scratch/stub"

# The tree that a lane runs in: stubs for all that ci-lane.sh and oracles.sh start, and a little to read.
stubs=(bin/{lake,lean,python3,ldd} .lake/build/bin/mitos-{gate,test} eval/score/.lake/build/bin/mitos-score
  eval/oracle/{test.sh,trace/fetch-pins.sh})
mapfile -t -O "${#stubs[@]}" stubs < <(cd "$here" && git ls-files '.github/scripts/*.sh' '.claude/scripts/*.sh')
(
  mkdir "$scratch/tree" && cd "$scratch/tree"
  printf '%s\n' "${stubs[@]%/*}" gate/MitosGate/Workflow eval/diff eval/fixtures/{one,two} eval/mutants/MutantsTest/Suite core/.lake | sort -u | xargs mkdir -p
  for p in "${stubs[@]}"; do ln "$scratch/stub" "$p"; done
  touch eval/mutants/MutantsTest/Suite/{A,B}.lean
  echo 1 | tee eval/diff/.go-version lean-toolchain > gate/MitosGate/Workflow/CiSelect.lean
  git init -q && git add gate lean-toolchain
  git -c user.name=t -c user.email=t@example.invalid -c commit.gpgsign=false -c core.hooksPath=/dev/null commit -qm t
)

# dry <tree> <event> <lane> <n>: run the lane so that its call number n fails, or none when n is 0.
dry() {
  local status=0
  rm -rf "$1.temp" "$1.calls" "$1.calls.cache" && mkdir "$1.temp" && : > "$1.calls"
  (cd "$1" && env ROOT="$1" CALLS="$1.calls" FAIL_AT="$4" LAKE_NO_CACHE=1 GITHUB_EVENT_NAME="$2" \
    SKIP="${SKIP-eval/mutants/MutantsTest/Suite/A.lean eval/cheats/d gate-test/A.lean examples/acme/Plugins/C.lean tools/B.lean}" RUNNER_TEMP="$1.temp" GITHUB_STEP_SUMMARY=/dev/null PATH="$1/bin:$PATH" \
    bash .github/scripts/ci-lane.sh "$3") > "$1.log" 2>&1 || status=1
  [ ! -e "$1.calls.cache" ] || fail "$3 runs a command without LAKE_NO_CACHE=1: $(head -n 1 "$1.calls.cache")"
  return "$status"
}

# lane <root> <event>.<lane>: check one job or lane. The file $work/<event>.<lane> gets its calls, without
# those that prepare every lane.
lane() {
  local tree=$work/tree/$2 event=${2%%.*} name=${2#*.} all i
  mkdir -p "$work/tree" && cp -al "$scratch/tree" "$tree"
  cp --remove-destination "$1"/.github/scripts/{ci-lane,oracles}.sh "$tree/.github/scripts/"
  dry "$tree" "$event" "$name" 0 || fail "$2 fails when all its commands pass: $(tail -n 3 "$tree.log")"
  mapfile -t all < "$tree.calls"
  # The runner's lane has no checkout, only the files that it declares.
  [ "$name" = run-tests-0 ] || [ "$event" != pull_request ] || [[ ${all[0]:-} == "bin/lean "*" drop "*" $name" ]] \
    || fail "$2 does not first delete the files that it does not read"
  printf '%s\n' "${all[@]}" | grep -vE '^(bin/lean .*|bin/lake build --no-build mitos-gate .*|.*/mitos-gate units plan|.*/runner-inputs\.sh check|)$' \
    > "$work/$2" || fail "$2 runs no check"
  for ((i = 1; i <= ${#all[@]}; i++)); do
    if dry "$tree" "$event" "$name" "$i"; then fail "$2 passes when this fails: ${all[i - 1]}"; fi
  done
}

# The lanes that the script can run, as the patterns of its dispatch.
arms() { sed -nE 's/^      ([a-z][a-z0-9-]*\*?)\) .*;;$/\1/p' "$1"; }

# check <root> [<event>.<lane>...]: with no lane, one run of each. Two shards of a kind stand for the rest.
check() {
  local root=$1 script=$1/.github/scripts/ci-lane.sh pr all runs l arm pid pids=() bad='' found want x
  shift
  pr=$(bash "$script" --pr-lanes) && all=$(bash "$script" --lanes) || fail "ci-lane.sh does not list its lanes"
  [ -n "$(arms "$script")" ] || fail "the lanes that ci-lane.sh can run are not found"
  while read -r arm; do
    found=''
    # shellcheck disable=SC2254 # an arm is a pattern
    for l in $pr $all; do case $l in $arm) found=1 ;; esac; done
    [ -n "$found" ] || fail "ci-lane.sh can run the lane $arm, but does not list it"
  done < <(arms "$script")

  # shellcheck disable=SC2086 # a list of lanes
  runs=${*:-push.rules push.accept pull_request.build $(printf 'pull_request.%s ' $pr)}
  mkdir -p "$work"
  for l in $runs; do
    case $l in *-[2-9]) continue ;; esac
    lane "$root" "$l" & pids+=("$!")
  done
  for pid in "${pids[@]}"; do wait "$pid" || bad=1; done
  [ -z "$bad" ] || exit 1

  while IFS='|' read -r l want; do
    found=$(cat "$work"/{push,pull_request}."$l" 2>/dev/null || true)
    [ -n "$found$*" ] || fail "there is no lane $l to run $want"
    [ -z "$found" ] || grep -qF -- "$want" <<< "$found" || fail "the lane $l does not run $want"
  done <<< "$must"
  for l in "$work"/p*.*; do
    ! grep -qF 'accept --all --lint-only' "$l" || head -n 1 "$l" | grep -qF 'accept --all --lint-only' \
      || fail "${l##*/} does not lint the plugins before it does anything else"
  done
  x=$(grep -hE '^bin/lake .*acme' "$work"/p*.* | grep -vE ' --no-build | mitos-gate sandbox build ' || true)
  [ -z "$x" ] || fail "a plugin is built outside the sandbox: $x"
  # The tree goes to every lane and to prove, so code that an agent can merge must not run before it is packed.
  x=$(grep -vE '^bin/(lake build --wfail mitos-gate |ldd )' "$work/pull_request.build" 2>/dev/null || true)
  [ -z "$x" ] || fail "build runs more than the build of the gate: $x"
  x=$(cd "$work" && sha256sum p*.* | sort | uniq -w 64 -D | awk '{ print $2 }' | paste -sd ' ')
  [ -z "$x" ] || fail "these lanes run the same checks: $x"
}

# A plain `lake build` exits 0 on a warning. `warningAsError` misses Lake's own, such as a missing
# `module` header. The programs of `lake test` for the root and run/ come from builds checked here.
wfail() {
  local root=$1 file got
  for file in "$root"/.github/scripts/{ci-lane,mutants-warn,oracles,units-report}.sh "$root"/.github/workflows/*.yml; do
    got=$(grep -vE '^[[:space:]]*#' "$file" \
      | grep -oE "(^|[^[:alnum:]_./-])lake(( (--dir|-d) [^ ]+)? build| (--dir|-d) eval/[a-z]+ test)( [^ ')]+)?" \
      | grep -vE ' (build|test) --wfail$| build --no-build$' || true)
    [ -z "$got" ] || fail "${file##*/} runs $(head -1 <<<"$got") without --wfail right after the command, so a warning passes"
  done
  [ "$(grep -cFx 'lake --dir run build --wfail || status=$?' "$root/.github/scripts/run-boundary.sh")" = 1 ] \
    || fail "run-boundary.sh does not build run/ with --wfail, so a warning passes"
}

# skips <root>: a lane starts none of the commands of a unit that is skipped, and still runs its other checks. It
# starts them all when the skipped unit is another one, also when only a part of its units is skipped.
skips() {
  local tree lane units cmd other some
  tree=$(mktemp -d "$scratch/skips.XXXX")
  rm -rf "$tree" && cp -al "$scratch/tree" "$tree"
  cp --remove-destination "$1"/.github/scripts/{ci-lane,oracles}.sh "$tree/.github/scripts/"
  while IFS='|' read -r lane units cmd; do
    other=${cmd##*|} cmd=${cmd%|*} # the commands are a pattern with bars
    SKIP="x $units" dry "$tree" pull_request "$lane" 0 || fail "$lane fails when it skips $units"
    ! grep -qE -- "$cmd" "$tree.calls" || fail "$lane runs $units, though they are skipped"
    grep -qE -- "$other" "$tree.calls" || fail "$lane does not run $other when it skips $units"
    some=${units#* }
    [ "$some" != "$units" ] || some=$units-2
    SKIP="$some" dry "$tree" pull_request "$lane" 0 || fail "$lane fails when it skips $some"
    [ "$(grep -cE -- "$cmd" "$tree.calls")" = "$(tr -cd '^' <<< "$cmd" | wc -c)" ] || fail "$lane does not run all of $units when it skips $some"
  done <<'TABLE'
run-tests-0|check/run|^bin/lake --dir run test|runner-inputs.sh check
kernel|check/kernel|^bin/lake check|drop
core|check/core-contract|^.lake/build/bin/mitos-gate core|run-boundary.sh
core|check/run-boundary|^.github/scripts/run-boundary.sh|mitos-gate core
eval|check/oracles|^bin/lake --dir eval/diff test|^eval/oracle/test.sh|^bin/lake --dir eval/score exe trace-labels|^bin/lake --dir eval/score exe lean-imports impact|mitos-score eval/fixtures/two
eval|eval/fixtures/one eval/fixtures/two|^eval/score/.lake/build/bin/mitos-score eval/fixtures/one|^eval/score/.lake/build/bin/mitos-score eval/fixtures/two|oracle/test.sh
eval-1|eval/mutants/MutantsTest/Suite/A.lean eval/mutants/MutantsTest/Suite/B.lean|^bin/lake --dir eval/mutants test|drop
gate-tests-0|check/gate-tests|^.lake/build/bin/mitos-test --native|drop
TABLE
}

# events <root>: without the variables of CI, the rules compare the vendored folders with main, or with upstream if
# something there is not committed. In CI nothing takes the place of a missing variable.
events() {
  local tree head
  tree=$(mktemp -d "$scratch/events.XXXX")
  rm -rf "$tree" && cp -a "$scratch/tree" "$tree"
  cp --remove-destination "$1"/.github/scripts/{ci-lane,oracles}.sh "$tree/.github/scripts/"
  rm "$tree/.github/scripts/vendor-provenance.sh"
  printf '#!/bin/bash\necho "${EVENT_NAME:-} ${BEFORE_SHA:-} ${HEAD_SHA:-}" > "$ROOT.event"\n' > "$tree/.github/scripts/vendor-provenance.sh"
  chmod +x "$tree/.github/scripts/vendor-provenance.sh"
  git -C "$tree" branch -M main
  head=$(git -C "$tree" rev-parse HEAD)
  event() {
    (unset EVENT_NAME BASE_SHA HEAD_SHA BEFORE_SHA; GITHUB_ACTIONS=$1 dry "$tree" '' rules 0) || { cat "$tree.log" >&2; fail "the rules fail with GITHUB_ACTIONS=$1"; }
    [ "$(cat "$tree.event")" = "$2" ] || fail "the rules compare '$(cat "$tree.event")' and not '$2' with GITHUB_ACTIONS=$1"
  }
  event true '  '
  event '' "push $head $head"
  mkdir -p "$tree/gate/vendor" && touch "$tree/gate/vendor/new"
  event '' "push  $head"
}

if [ $# -eq 1 ]; then check "$1"; wfail "$1"; skips "$1"; events "$1"; exit; fi
check "$here"
events "$here"
skips "$here"
wfail "$here"
printf 'ok   every lane is listed, runs its checks and fails when one of them fails\n'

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
  for file in tests/contracts/{extract.json,run.jsonl,web/go.mod,sdk/go.mod} run/Product.lean run/RunTest/Suite/Graph.lean; do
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
printf 'ok   the runner takes its declared inputs and nothing else\n'

# mutate <name> <lanes> <file> <old> <new>: the check of these lanes refuses a copy with this change. They run
# side by side, and `settle` waits for them.
mutants=()
mutate() {
  local work=$scratch/m/$1
  mkdir -p "$work/root" && cp -r "$here/.github" "$work/root/"
  python3 -I -c 'import sys,pathlib; p=pathlib.Path(sys.argv[1]); s=p.read_text(); assert sys.argv[2] in s, sys.argv[2]; p.write_text(s.replace(sys.argv[2], sys.argv[3], 1))' \
    "$work/root/$3" "$4" "$5"
  (
    # shellcheck disable=SC2086 # a list of lanes
    if (case $2 in wfail | skips) "$2" "$work/root" ;; *) check "$work/root" $2 ;; esac) >/dev/null 2>&1; then
      fail "mutation $1 passed"
    fi
    printf 'ok   refuses %s\n' "$1"
  ) & mutants+=("$!")
  [ $((${#mutants[@]} % 8)) != 0 ] || settle
}
settle() {
  local pid bad=''
  for pid in "${mutants[@]}"; do wait "$pid" || bad=1; done
  [ -z "$bad" ] || exit 1
  mutants=()
}
sh=.github/scripts/ci-lane.sh ora=.github/scripts/oracles.sh pr=pull_request
suite='  step "Every app token is narrowed in trusted" .github/scripts/app-token.test.sh'
mutate step-swallowed $pr.core "$sh" "$suite" "$suite || true"
mutate steps-swallow $pr.kernel "$sh" '( "$@" );' '( "$@" ) || echo failed;'
mutate steps-do-nothing $pr.kernel "$sh" 'shift; ( "$@" ); printf' 'shift; printf'
mutate errexit-off $pr.kernel "$sh" 'cd "$(dirname "$0")/../.."' $'set +e\ncd "$(dirname "$0")/../.."'
mutate cache-on $pr.kernel "$sh" 'cd "$(dirname "$0")/../.."' $'export LAKE_NO_CACHE=0\ncd "$(dirname "$0")/../.."'
mutate cheat-status-dropped $pr.cheat-shard-0 "$sh" '  return "$status"' '  return 0'
mutate oracle-swallowed $pr.eval "$ora" 'eval/oracle/test.sh' 'eval/oracle/test.sh || true'
mutate lane-does-nothing $pr.lean-tests-0 "$sh" 'lean-tests-*) lean_tests "${lane#lean-tests-}" ;;' 'lean-tests-*) : ;;'
mutate cheat-skips-dropped $pr.cheat-shard-0 "$sh" ' "${skip[@]}" \' ' \'
mutate plugin-skips-dropped $pr.accept-0 "$sh" 'accept-ci run "${skip[@]}"' 'accept-ci run'
mutate suites-get-plugins $pr.lean-tests-0 "$sh" 'skips gate-test/ tools/)
  step' 'skips "")
  step'
mutate skips-dropped $pr.lean-tests-0 "$sh" '$lean_test_shards" "${skip[@]}" --record-dir' '$lean_test_shards" --record-dir'
mutate mutant-skips-dropped $pr.eval-1 "$sh" '--jobs 2 "${skip[@]}"' '--jobs 2'
mutate no-unit-runs $pr.core "$sh" 'if skipped "$1"; then' 'if true; then'
mutate one-skipped-is-all skips "$sh" '|| return 1; done' '&& return; done; false'
mutate skipped-units-run skips "$sh" 'if skipped "$1"; then' 'if false; then'
mutate lane-runs-another "$pr.eval $pr.eval-1" "$sh" 'eval-1) eval_mutants ;;' 'eval-1) eval_lane ;;'
mutate shard-is-fixed "$pr.cheat-shard-0 $pr.cheat-shard-1" "$sh" '--shard "$1/$cheat_shards"' '--shard 0/3'
mutate lane-not-listed $pr.core "$sh" 'core kernel eval eval-1' 'core eval eval-1'
mutate acceptance-not-listed $pr.core "$sh" '  for ((i = 0; i < accept_shards; i++)); do' '  for ((i = 0; i < 0; i++)); do'
mutate core-not-paranoid $pr.core "$sh" 'mitos-gate core --paranoid' 'mitos-gate core'
mutate kernel-not-checked $pr.kernel "$sh" "'cd core && lake check'" "'cd core && lake build --wfail'"
mutate judge-dropped push.accept "$sh" '  step "Every plugin is accepted" lake exe mitos-gate accept --all --judge'$'\n' ''
mutate worker-lists $pr.accept-0 "$sh" 'mitos-gate accept-ci run' 'mitos-gate accept-ci list'
mutate cheats-not-run $pr.cheat-shard-0 "$sh" 'mitos-gate cheats --jobs' 'mitos-gate units --jobs'
mutate lint-last push.accept "$sh" $'\naccept() {\n' $'\naccept() {\n  step "Build" lake --dir examples/acme build --wfail\n'
mutate plugins-built-on-the-runner $pr.eval "$sh" 'eval/score build --no-build acme/Models' 'eval/score build --wfail acme/Models'
mutate files-kept $pr.kernel "$sh" $'    elif [ "$lane" = kernel ]; then\n      step "On a pull request, delete the files this lane does not read" project "$lane"\n' $'    elif [ "$lane" = kernel ]; then\n      true\n'
mutate files-of-another-lane $pr.eval-1 "$sh" 'project "$lane"
      step "The handed' 'project eval
      step "The handed'
mutate files-kept-in-build $pr.build "$sh" 'cannot depend on them" project build' 'cannot depend on them" true'
mutate core-built-too-early $pr.build "$sh" '  step "The gate binary does not need' $'  step "Core" lake --dir core build --wfail\n  step "The gate binary does not need'
mutate warnings-pass-in-build wfail "$sh" 'lake build --wfail "${targets[@]}"' 'lake build "${targets[@]}"'
mutate warnings-pass-in-core wfail "$sh" 'lake --dir core build --wfail' 'lake --dir core build'
mutate warnings-pass-in-diff wfail .github/scripts/oracles.sh 'eval/diff build --wfail' 'eval/diff build'
mutate warnings-pass-in-diff-test wfail .github/scripts/oracles.sh 'eval/diff test --wfail' 'eval/diff test'
mutate warnings-pass-in-score wfail "$sh" 'eval/score build --wfail' 'eval/score build'
mutate warnings-pass-in-mutants wfail "$sh" 'eval/mutants test --wfail -- ' 'eval/mutants test -- --wfail '
nightly=.github/workflows/nightly.yml canary=.github/workflows/canary.yml bench=.github/workflows/bench.yml
mutate warnings-pass-in-nightly-root wfail "$nightly" ' - run: lake build --wfail' ' - run: lake build'
mutate warnings-pass-in-nightly-mutants wfail "$nightly" 'eval/mutants build --wfail' 'eval/mutants build'
mutate warnings-pass-in-nightly-score wfail "$nightly" 'eval/score build --wfail' 'eval/score build'
mutate warnings-pass-in-nightly-diff wfail "$nightly" 'eval/diff build --wfail' 'eval/diff build'
mutate warnings-pass-in-nightly-diff-test wfail "$nightly" 'eval/diff test --wfail' 'eval/diff test'
mutate warnings-pass-in-nightly-gate wfail "$nightly" 'lake build --wfail mitos-gate' 'lake build mitos-gate'
mutate warnings-pass-in-nightly-run wfail "$nightly" 'run build --wfail mitos' 'run build mitos'
mutate warnings-pass-in-canary wfail "$canary" $'lake build --wfail\n          (cd core' $'lake build\n          (cd core'
mutate warnings-pass-in-canary-lint wfail "$canary" 'lake build --wfail LintLibraries' 'lake build LintLibraries'
mutate warnings-pass-in-canary-mutants wfail "$canary" $'eval/mutants build --wfail\n          lake' $'eval/mutants build\n          lake'
mutate warnings-pass-in-bench-gate wfail "$bench" 'lake build --wfail mitos-gate' 'lake build mitos-gate'
mutate warnings-pass-in-bench-run wfail "$bench" 'lake -d run build --wfail' 'lake -d run build'
mutate warnings-pass-in-mutants-warn wfail .github/scripts/mutants-warn.sh 'eval/mutants build --wfail' 'eval/mutants build'
mutate warnings-pass-in-units-report wfail .github/scripts/units-report.sh 'lake build --wfail' 'lake build'
mutate warnings-pass-in-run wfail .github/scripts/run-boundary.sh 'run build --wfail' 'run build'
settle
