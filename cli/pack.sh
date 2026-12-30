#!/usr/bin/env bash
# Pack a built mitos for download, and check that it runs where there is no Lean.
#   cli/pack.sh <program> <target> <folder>     writes <folder>/mitos-<target>.tar.gz
set -euo pipefail
program=$1 target=$2 out=$3
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$out" "$tmp/bin" "$tmp/try"
install -m 755 "$program" "$tmp/bin/mitos"
strip "$tmp/bin/mitos"
# macOS runs no program whose signature does not fit, and strip changes the program.
if [ "$(uname -s)" = Darwin ]; then codesign --force --sign - "$tmp/bin/mitos"; fi
tar -czf "$out/mitos-$target.tar.gz" -C "$tmp/bin" mitos

bare() { env -i HOME="$tmp" PATH=/usr/bin:/bin "$@"; }
if bare sh -c 'command -v lean'; then echo "pack.sh: there is a Lean on the bare PATH, so this shows nothing" >&2; exit 1; fi
cd "$tmp/try"
tar -xzf "$out/mitos-$target.tar.gz"
printf '%s\n' '[[wire]]' 'from = "job"' 'follow = "starts"' 'to = "job"' \
  '[[link]]' 'rel = "starts"' 'from = "nightly"' 'to = "backup"' 'at = "crontab"' > mitos.toml
git init -q .
answer=$(bare ./mitos ask nightly)
case "$answer" in
  *"missing: none"*"backup  crontab"*) ;;
  *) echo "pack.sh: the packed program gave a wrong answer: $answer" >&2; exit 1 ;;
esac
echo "packed: $out/mitos-$target.tar.gz, $(($(wc -c < "$out/mitos-$target.tar.gz") / 1000000)) MB"
