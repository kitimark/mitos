#!/usr/bin/env bash
set -euo pipefail

ELAN_VERSION="v4.2.4"
case "$(uname -s) $(uname -m)" in
  "Linux x86_64")
    ELAN_ARCHIVE="elan-x86_64-unknown-linux-gnu.tar.gz"
    ELAN_SHA256="42b94d4244e8353142c456ec0e4ca6528fd898a6c604d4059f494e706e431f63" ;;
  "Linux aarch64")
    ELAN_ARCHIVE="elan-aarch64-unknown-linux-gnu.tar.gz"
    ELAN_SHA256="05febd124d84ebf994b2e7479922a5650b1e950c17ae3bd1ddd776b65bb72bf9" ;;
  "Darwin arm64")
    ELAN_ARCHIVE="elan-aarch64-apple-darwin.tar.gz"
    ELAN_SHA256="7ad829861392c718dfebde3a83b5c8508df47be02af68894b094b0b3952616e5" ;;
  *) echo "::error::no pinned elan for $(uname -s) $(uname -m)"; exit 1 ;;
esac
ELAN_URL="https://github.com/leanprover/elan/releases/download/${ELAN_VERSION}/${ELAN_ARCHIVE}"
attempts=5
delay="${INSTALL_RETRY_DELAY:-10}"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
echo "Downloading elan ${ELAN_VERSION}."
n=1
until curl -sSfL --connect-timeout 30 --max-time 180 -o "$tmp/$ELAN_ARCHIVE" "$ELAN_URL"; do
  if [ "$n" -ge "$attempts" ]; then
    echo "::error::download of $ELAN_URL failed after $attempts attempts"
    exit 1
  fi
  echo "download failed (attempt $n of $attempts); retrying in $((delay * n))s."
  sleep $((delay * n))
  n=$((n + 1))
done
if command -v sha256sum > /dev/null; then
  echo "$ELAN_SHA256  $tmp/$ELAN_ARCHIVE" | sha256sum -c -
else
  echo "$ELAN_SHA256  $tmp/$ELAN_ARCHIVE" | shasum -a 256 -c -
fi
tar -xzf "$tmp/$ELAN_ARCHIVE" -C "$tmp" elan-init
"$tmp/elan-init" -y --default-toolchain none

echo "$HOME/.elan/bin" >> "${GITHUB_PATH:-/dev/null}"
