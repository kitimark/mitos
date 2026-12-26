#!/usr/bin/env bash
# The runner uses the same build artifact as other lanes, plus these tracked inputs.
set -euo pipefail
fail() { echo "::error::runner inputs: $*" >&2; exit 1; }

files=(
  .github/actions/setup/action.yml .github/scripts/{ci-lane,runner-inputs,background,install-elan,install-bubblewrap,install-toolchains}.sh
  lean-toolchain lake-manifest.json core/{lakefile.toml,lake-manifest.json,MitosTable.lean,MitosProtocol/{ByteSplit,Identifier,PathClass,PathList}.lean}
  tests/contracts/{extract.json,run.jsonl,web/go.mod,sdk/go.mod}
  run/{lakefile.toml,lake-manifest.json,lean-toolchain,Product.lean,MitosRun.lean,RunTest.lean}
  run/{repos.tsv,pinned-pairs.tsv,lakefile-reviewed.tsv,test-files-reviewed.tsv,releases-reviewed.tsv,check-evidence.sh} run/RunTest/{Record.lean,mkfixtures.sh}
)
dirs=(core/Mitos examples/acme run/MitosRun run/RunTest/{Suite,Json,Query})
for path in "${files[@]}" "${dirs[@]}"; do
  [[ $(realpath -e "$path" 2>/dev/null) == "$PWD/$path" ]] || fail "missing or symlinked $path"
done
for path in "${files[@]}"; do [[ -f $path ]] || fail "not a file: $path"; done
for path in "${dirs[@]}"; do [[ -d $path ]] || fail "not a directory: $path"; done

# Pin the source bytes at handover. The trusted build artifact arrives separately.
# Reject links before hashing, including links inside a directory in the list.
source_digests() {
  local paths=$RUNNER_TEMP/runner-paths
  xargs -0 -r realpath -ez --relative-to="$PWD" -- < "$paths" | cmp -s - "$paths" \
    || fail 'missing or symlinked runner source'
  while IFS= read -r -d '' path; do
    [[ -f $path ]] || fail "not a file: $path"
  done < "$paths"
  LC_ALL=C sort -z "$paths" | xargs -0 -r sha256sum -z --
}

case ${1:-} in
  pack)
    git log -1 --format='%H %T' > "$RUNNER_TEMP/runner-revision"
    git diff --quiet -- tests/contracts && git diff --cached --quiet HEAD -- tests/contracts \
      || fail 'contract fixtures differ from the revision'
    git ls-files -z --error-unmatch -- "${files[@]}" "${dirs[@]}" > "$RUNNER_TEMP/runner-paths"
    source_digests > "$RUNNER_TEMP/runner-digests"
    tar -cf "$RUNNER_TEMP/runner-inputs.tar" --no-recursion --null -T "$RUNNER_TEMP/runner-paths" \
      -C "$RUNNER_TEMP" runner-revision runner-digests
    ;;
  check)
    [[ -x .lake/build/bin/mitos-gate && -d core/.lake/packages ]] || fail 'missing build inputs'
    for path in runner-revision runner-digests; do
      [[ -f $path && ! -L $path ]] || fail "missing or symlinked $path"
    done
    read -r commit tree < runner-revision
    [[ $commit == "${GITHUB_SHA:?}" && $tree =~ ^[a-f0-9]{40}$ ]] || fail 'wrong revision'
    [[ ! -e .git && ! -L .git && ! -e docs/process.md ]] || fail 'unexpected repository or omitted path'
    if git rev-parse --git-dir 2>/dev/null ||
       git cat-file -e HEAD:docs/process.md 2>/dev/null ||
       git --work-tree="$RUNNER_TEMP" restore -- docs/process.md 2>/dev/null; then
      fail 'source checkout accessible through Git'
    fi
    find . \( -path ./.lake -o -path ./core/.lake -o -path ./runner-revision -o -path ./runner-digests \) \
      -prune -o ! -type d -printf '%P\0' > "$RUNNER_TEMP/runner-paths"
    source_digests | cmp -s - runner-digests \
      || fail 'missing, changed or unexpected runner source'
    ;;
  *) fail 'expected pack or check' ;;
esac
