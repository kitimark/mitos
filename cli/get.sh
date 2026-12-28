#!/usr/bin/env bash
# Download mitos and put it in a folder on PATH. It needs no Lean.
#   curl -fsSL https://raw.githubusercontent.com/kitimark/mitos/main/cli/get.sh | bash
#   ... | bash -s -- <folder>       the default is ~/.local/bin
# MITOS_VERSION=cli-0123456789ab takes that release and not the newest.
set -euo pipefail
to=${1:-$HOME/.local/bin}
from=${MITOS_URL:-https://github.com/kitimark/mitos/releases}
list=${MITOS_LIST:-https://api.github.com/repos/kitimark/mitos/releases?per_page=50}
version=${MITOS_VERSION:-latest}
fail() { echo "get.sh: $*" >&2; exit 1; }

case "$(uname -s) $(uname -m)" in
  "Linux x86_64") target=linux-x64 ;;
  "Linux aarch64" | "Linux arm64") target=linux-arm64 ;;
  "Darwin arm64") target=macos-arm64 ;;
  *) fail "there is no download for $(uname -s) $(uname -m). Build it from a checkout with cli/install.sh" ;;
esac
file=mitos-$target.tar.gz
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
download() { curl -fsSL --retry 3 --connect-timeout 30 -o "$tmp/$1" "$2/$1"; }

if [ "$version" = latest ]; then
  dir=$from/latest/download
  # Each system has its own build, and the one for macOS can come hours later. GitHub does not list releases by date.
  if ! download "$file.sha256" "$dir" 2> /dev/null; then
    dir=$(curl -fsSL --retry 3 --connect-timeout 30 "$list" | grep -oE '"(published_at|browser_download_url)": *"[^"]*"' |
      awk -F'"' -v f="/$file.sha256" '$2 == "published_at" { at = $4; next }
        substr($4, length($4) - length(f) + 1) == f { print at, substr($4, 1, length($4) - length(f)) }' |
      sort | tail -n 1 | cut -d ' ' -f 2-) || true
    [ -n "$dir" ] || fail "no release has $file"
    echo "the newest release has no $file yet. This is from ${dir##*/}"
  fi
else dir=$from/download/$version; fi
for f in "$file.sha256" "$file"; do download "$f" "$dir" || fail "cannot download $dir/$f"; done
# The hash shows a broken download. It comes from the same place, so it does not show who made the file.
want=$(awk -v f="$file" '$2 == f { print $1 }' "$tmp/$file.sha256")
if command -v sha256sum > /dev/null; then got=$(sha256sum < "$tmp/$file"); else got=$(shasum -a 256 < "$tmp/$file"); fi
if [ -z "$want" ] || [ "$want" != "${got%% *}" ]; then fail "the hash of $file is not the one in $file.sha256. Nothing was installed. Try again"; fi
tar -xzf "$tmp/$file" -C "$tmp" mitos
mkdir -p "$to"
# The rename lets a running copy finish.
install -m 755 "$tmp/mitos" "$to/.mitos.new"
mv -f "$to/.mitos.new" "$to/mitos"
echo "installed: $to/mitos"
case ":$PATH:" in *":$to:"*) ;; *) echo "$to is not on PATH. Add it, or call the program by its full name." ;; esac
echo "next: cd <your project> && mitos setup"
