#!/usr/bin/env bash
# Runs shellcheck over every shell script that Git tracks under run/ (#1118). It fails when shellcheck
# reports a finding, is missing, or Git lists no script, so the step cannot pass by checking nothing.
set -euo pipefail
cd "$(dirname "$0")/../.."
command -v shellcheck >/dev/null || { echo "::error::shellcheck is not installed" >&2; exit 1; }
mapfile -d '' files < <(git ls-files -z -- 'run/*.sh')
[ "${#files[@]}" -gt 0 ] || { echo "::error::Git lists no shell script under run/" >&2; exit 1; }
printf 'shellcheck %s\n' "$(shellcheck --version | sed -n 's/^version: //p')"
printf '  %s\n' "${files[@]}"
shellcheck -- "${files[@]}"
