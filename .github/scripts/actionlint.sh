#!/usr/bin/env bash
# Runs actionlint, with shellcheck on each `run:` script, over every file of .github/workflows.
# The binary is the release's own, pinned by SHA256: building it needs a newer Go than mitos pins.
set -euo pipefail
cd "$(dirname "$0")/../.."
version=1.7.12
sha256=8aca8db96f1b94770f1b0d72b6dddcb1ebb8123cb3712530b08cc387b349a3d8
url=https://github.com/rhysd/actionlint/releases/download/v$version/actionlint_${version}_linux_amd64.tar.gz
attempts=5
delay="${INSTALL_RETRY_DELAY:-10}"
command -v shellcheck > /dev/null || { echo "::error::shellcheck is not installed" >&2; exit 1; }

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
n=1
until curl -sSfL --connect-timeout 30 --max-time 180 -o "$tmp/actionlint.tar.gz" "$url"; do
  if [ "$n" -ge "$attempts" ]; then
    echo "::error::download of $url failed after $attempts attempts" >&2
    exit 1
  fi
  echo "download failed (attempt $n of $attempts); retrying in $((delay * n))s."
  sleep $((delay * n))
  n=$((n + 1))
done
echo "$sha256  $tmp/actionlint.tar.gz" | sha256sum -c -
tar -xzf "$tmp/actionlint.tar.gz" -C "$tmp" actionlint
"$tmp/actionlint" -version
"$tmp/actionlint" -shellcheck=shellcheck -pyflakes=
echo "ok: actionlint accepts every workflow"
