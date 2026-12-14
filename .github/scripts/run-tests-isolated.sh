#!/usr/bin/env bash
# Run the compiled runner suites without the Git checkout, home, or undeclared paths.
set -euo pipefail

[[ $# == 1 ]] || { echo "usage: $0 RECORD_DIR" >&2; exit 2; }
root=$(pwd -P)
out=$(realpath "$(dirname "$1")")/$(basename "$1")
[[ ! -e $out && ! -L $out ]] || { echo "runner record output already exists: $out" >&2; exit 1; }
toolchain=$(lean --print-prefix)
awk_bin=$(realpath -e "$(command -v awk)")
commit=$(git rev-parse HEAD)
tree=$(git rev-parse 'HEAD^{tree}')
inputs=(
  lean-toolchain lake-manifest.json core/lake-manifest.json core/Mitos core/.lake/packages
  .lake/build/bin/mitos-gate
  run/lakefile.toml run/repos.tsv run/pinned-pairs.tsv
  run/RunTest/Suite run/RunTest/mkfixtures.sh run/check-evidence.sh run/.lake/build/bin/mitos-run-test
  examples/acme
)
mounts=()
for path in "${inputs[@]}"; do
  src="$root/$path"
  canonical=$(realpath -e "$src" 2>/dev/null || :)
  case "$path" in
    core/Mitos|core/.lake/packages|examples/acme|run/RunTest/Suite) type=-d ;;
    *) type=-f ;;
  esac
  if [[ $canonical != "$src" ]] || ! test "$type" "$src"; then
    printf 'runner test input missing, wrong type, or a symlink: %s\n' "$path" >&2
    exit 1
  fi
  mounts+=(--ro-bind "$src" "/inputs/$path")
done

stage=$(mktemp -d "$(dirname "$out")/run-tests-record.XXXXXX")
trap 'rm -rf "$stage"' EXIT
bwrap --clearenv --unshare-pid --unshare-net --die-with-parent \
  --ro-bind /usr /usr --ro-bind /etc/ld.so.cache /etc/ld.so.cache \
  --ro-bind /bin /bin --ro-bind /lib /lib --ro-bind-try /lib64 /lib64 \
  --ro-bind "$toolchain" /lean --ro-bind "$awk_bin" /runner-bin/awk \
  --setenv PATH /runner-bin:/lean/bin:/usr/bin:/bin \
  --setenv MITOS_RUN_TEST_COMMIT "$commit" --setenv MITOS_RUN_TEST_TREE "$tree" \
  --setenv GITHUB_RUN_ID "${GITHUB_RUN_ID:-}" \
  --proc /proc --dev /dev --tmpfs /tmp --setenv HOME /tmp --setenv TMPDIR /tmp --setenv GIT_CONFIG_NOSYSTEM 1 \
  "${mounts[@]}" --bind "$stage" /records --chdir /inputs \
  -- /bin/bash -euc '
    if [[ -e /inputs/docs/process.md || -e "$1/docs/process.md" || -e "$1/.git" ]] ||
       git --git-dir="$1/.git" cat-file -e HEAD:docs/process.md 2>/dev/null ||
       git --git-dir="$1/.git" --work-tree=/tmp restore -- docs/process.md 2>/dev/null; then
      printf "runner tests can access the checkout or omitted paths\n" >&2
      exit 1
    fi
    echo "ok   runner namespace excludes checkout paths, Git objects and restore"
    exec /inputs/run/.lake/build/bin/mitos-run-test --record-dir /records/evidence
  ' _ "$root"
test -s "$stage/evidence/record.tsv"
mv -T -- "$stage/evidence" "$out"
