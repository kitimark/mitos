#!/usr/bin/env bash
# The runner uses the same build artifact as other lanes, plus these tracked inputs.
set -euo pipefail
fail() { echo "::error::runner inputs: $*" >&2; exit 1; }

files=(
  .github/actions/setup/action.yml .github/scripts/{ci-lane,runner-inputs,install-elan,install-bubblewrap,install-toolchains}.sh
  lean-toolchain lake-manifest.json core/{lakefile.toml,lake-manifest.json,MitosTable.lean,MitosProtocol/{Identifier,PathList}.lean}
  run/{lakefile.toml,lake-manifest.json,lean-toolchain,MitosRun.lean,RunTest.lean}
  run/{repos.tsv,pinned-pairs.tsv,check-evidence.sh} run/RunTest/{Record.lean,mkfixtures.sh}
)
dirs=(core/Mitos examples/acme run/MitosRun run/RunTest/Suite)
for path in "${files[@]}" "${dirs[@]}"; do
  [[ $(realpath -e "$path" 2>/dev/null) == "$PWD/$path" ]] || fail "missing or symlinked $path"
done
for path in "${files[@]}"; do [[ -f $path ]] || fail "not a file: $path"; done
for path in "${dirs[@]}"; do [[ -d $path ]] || fail "not a directory: $path"; done

case ${1:-} in
  pack)
    git log -1 --format='%H %T' > "$RUNNER_TEMP/runner-revision"
    git ls-files -z --error-unmatch -- "${files[@]}" "${dirs[@]}" |
      tar -cf "$RUNNER_TEMP/runner-inputs.tar" --no-recursion --null -T - -C "$RUNNER_TEMP" runner-revision
    ;;
  check)
    [[ -x .lake/build/bin/mitos-gate && -d core/.lake/packages ]] || fail 'missing build inputs'
    read -r commit tree < runner-revision
    [[ $commit == "${GITHUB_SHA:?}" && $tree =~ ^[a-f0-9]{40}$ ]] || fail 'wrong revision'
    [[ ! -e .git && ! -L .git && ! -e docs/process.md ]] || fail 'unexpected repository or omitted path'
    if git rev-parse --git-dir 2>/dev/null ||
       git cat-file -e HEAD:docs/process.md 2>/dev/null ||
       git --work-tree="$RUNNER_TEMP" restore -- docs/process.md 2>/dev/null; then
      fail 'source checkout accessible through Git'
    fi
    ;;
  *) fail 'expected pack or check' ;;
esac
