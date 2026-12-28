#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
attempts=5
delay="${INSTALL_RETRY_DELAY:-10}"

toolchain_files_to_install() {
  # No shell source is shared with the canary. The NUL stream is data only.
  # Validate before any reads or writes. Both sides of each pipe must succeed.
  find . -name .lake -prune -o -name lean-toolchain -print0 |
    while IFS= read -r -d '' f; do
      if [[ ! $f =~ ^\./([A-Za-z0-9_.-]+/)*lean-toolchain$ || ! -f $f || -L $f ]] ||
          [[ $(stat -c %h -- "$f") != 1 ]]; then
        printf 'refusing ambiguous toolchain path %q\n' "$f" >&2
        exit 1
      fi
      printf '%s\0' "${f#./}"
    done
}
if [[ $# == 1 && $1 == --list ]]; then
  toolchain_files_to_install
  exit
fi
[[ $# == 0 ]] || { echo 'usage: install-toolchains.sh [--list]' >&2; exit 1; }

toolchains=$(toolchain_files_to_install \
  | while IFS= read -r -d '' f; do cat "$f" || exit 1; echo; done | sed '/^[[:space:]]*$/d' | sort -u)

[ -n "$toolchains" ] || { echo "::error::no lean-toolchain file found"; exit 1; }

for tc in $toolchains; do
  n=1
  until elan toolchain install "$tc"; do
    if [ "$n" -ge "$attempts" ]; then
      echo "::error::elan toolchain install $tc failed after $attempts attempts"
      exit 1
    fi
    echo "elan toolchain install $tc failed (attempt $n of $attempts); retrying in $((delay * n))s."
    sleep $((delay * n))
    n=$((n + 1))
  done
done
