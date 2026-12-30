#!/usr/bin/env bash
# setup.sh: build all parts. Programs, clones, stores and outputs go to $TRIAL, a folder outside of the repository.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); cli=$(cd "$here/../.." && pwd)
mkdir -p "${TRIAL:?name a folder for the outputs}"/{proto,repos,store,data,work,log,tmp,fmt/out}
(cd "$here/reader" && go build -o "$TRIAL/proto/part3" .)
# Today's reader, and the same with one key repaired and with ONLYMOD, for the comparison.
rm -rf "$TRIAL/proto/today"; cp -r "$cli/readers/go" "$TRIAL/proto/today"
(cd "$TRIAL/proto/today" && go build -o ../reader-base . && patch -s -p1 < "$here/scripts/today.patch" && go build -o ../reader-fix .)
if command -v npm > /dev/null; then
  rm -rf "$TRIAL/proto/tsreader"; cp -r "$cli/readers/ts" "$TRIAL/proto/tsreader"; (cd "$TRIAL/proto/tsreader" && rm -rf node_modules && npm run --silent build && mv ../app-* .)
  (cd "$here/table/js" && npm ci --silent)
fi
(cd "$here/table/go" && go build -o "$TRIAL/proto/fmtbench" .)
if command -v lake > /dev/null; then
  (cd "$here/join" && lean -c "$TRIAL/tmp/Join.c" Join.lean && leanc -O3 -o "$TRIAL/proto/join" "$TRIAL/tmp/Join.c")
  (cd "$here/table/lean" && ln -sf "$(ldconfig -p | awk '/libsqlite3.so.0/ {print $NF; exit}')" libsqlite3.so.0 && cc -O2 -fPIC -I"$(lean --print-prefix)/include" -c -o sq.o sq.c && lake build)
fi
echo "built in \$TRIAL/proto"
