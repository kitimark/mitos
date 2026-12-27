#!/usr/bin/env bash
# Build mitos and put it in a folder on PATH. It needs elan or Lean, and no Mathlib.
#   cli/install.sh [<folder>]     the default is ~/.local/bin
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
to=${1:-$HOME/.local/bin}
command -v lake > /dev/null || { echo "install.sh: there is no lake on PATH. Install elan first: https://lean-lang.org/install/" >&2; exit 1; }
lake --dir "$here" build mitos
mkdir -p "$to"
# The rename lets a running copy finish.
install -m 755 -s "$here/.lake/build/bin/mitos" "$to/.mitos.new"
mv -f "$to/.mitos.new" "$to/mitos"
echo "installed: $to/mitos"
case ":$PATH:" in *":$to:"*) ;; *) echo "$to is not on PATH. Add it, or call the program by its full name." ;; esac
echo "next: cd <your project> && mitos setup"
