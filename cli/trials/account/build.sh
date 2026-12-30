#!/usr/bin/env bash
# Copies the readers of this checkout, adds the walk, and builds all into a new folder: build.sh <new folder>
#   ts-old/js/main.js and ts/js/main.js: the TypeScript reader today, and with the walk. go/reader: with ACCOUNT=1 it has the walk. vta/vtacheck
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); readers=$here/../../readers; to=$1
mkdir "$to"; to=$(cd "$to" && pwd)
cp -r "$readers/ts" "$to/ts-old"; cp -r "$readers/ts" "$to/ts"; cp -r "$readers/go" "$to/go"; cp -r "$here/vta" "$to/vta"
cp "$here/ts/account.ts" "$to/ts/"; patch -s -d "$to/ts" -p1 < "$here/ts/reader.patch"
cp "$here/go/account.go" "$to/go/"; patch -s -d "$to/go" -p1 < "$here/go/reader.patch"
for d in ts-old ts; do (cd "$to/$d" && npm ci --ignore-scripts --no-audit --no-fund --silent && npx tsc -p .); done
(cd "$to/go" && go build -o reader .); (cd "$to/vta" && go build -o vtacheck .)
echo "built in $to"
