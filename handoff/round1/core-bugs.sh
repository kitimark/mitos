#!/bin/bash
# The proved findings of slice `core`. M is a built `mitos` at ab4599a4, W the checkout, T an empty folder.
set -u; M=${M:?} W=${W:?} T=${T:?}
echo "## 1. CI never compiles Mitos/Search.lean: a false theorem in it passes the build of CI"
cp "$W/cli/Mitos/Search.lean" "$T/Search.bak"
printf '\ntheorem Mitos.wrong : 1 = 2 := by decide\n' >> "$W/cli/Mitos/Search.lean"
lake --dir "$W/cli" build --wfail mitos-cli-test 2>&1 | tail -1; lake --dir "$W/cli" build --wfail Mitos 2>&1 | tail -3
cp "$T/Search.bak" "$W/cli/Mitos/Search.lean"

echo "## 2. A reader that does not say 'read' for a relation, and the answer is COMPLETE"
mkdir -p "$T/go/shape" && cd "$T/go" && git init -q .
printf 'module ex.test/a\n\ngo 1.24\n' > go.mod
printf 'package shape\n\nfunc Price() int { return 2 }\n\nfunc Total() int { return Price() }\n' > shape/shape.go
GOCACHE=$(go env GOCACHE); export GOCACHE; export XDG_CACHE_HOME=$T/cache
"$M" ask shape.Total --use grpc >/dev/null
R=$(ls -d "$T"/cache/mitos/go-*); mv "$R/reader" "$R/real"
printf '#!/bin/sh\n%s/real "$@" | grep -v "\\"rel\\":\\"can-be\\".*\\"read\\":true"\n' "$R" > "$R/reader"; chmod +x "$R/reader"; rm -rf .git/mitos-read
"$M" ask shape.Total --use grpc | head -1; unset XDG_CACHE_HOME; rm -rf .git/mitos-read

echo "## 3. A NO for a pattern does not name the Go reader, and is OPEN without it"
printf 'package shape\n\nimport "reflect"\n\nfunc Price() int { return 2 }\n\nfunc Dyn(v any) { reflect.ValueOf(v).Call(nil) }\n' > shape/shape.go
cat > mitos.toml <<'T'
use = ["grpc"]
complete = ["handles", "publishes"]
[[wire]]
from = "code"
follow = "publishes"
to = "topic"
[[wire]]
from = "topic"
follow = "handles"
to = "job"
[[link]]
rel = "handles"
from = "ordA"
to = "k"
[[link]]
rel = "publishes"
from = "shape.Price"
to = "late"
T
"$M" ask 'ord*' --to code:shape.Price | head -1
mkdir -p "$T/bin"; for t in git grep sh; do ln -sf "$(command -v $t)" "$T/bin/$t"; done
PATH=$T/bin "$M" ask 'ord*' --to code:shape.Price | head -3

echo "## 4. COMPLETE because the list of units is empty: one unrelated Go file opens it"
mkdir -p "$T/hand" && cd "$T/hand" && git init -q . && echo "start('c')" > job.py
printf 'use = ["grpc"]\n[[wire]]\nfrom = "job"\nfollow = "starts"\nto = "job"\n[[link]]\nrel = "starts"\nfrom = "a"\nto = "b"\n[[link]]\nrel = "starts"\nfrom = "x"\nto = "c"\n' > mitos.toml
"$M" ask a | head -1; printf 'module ex.test/b\n\ngo 1.24\n' > go.mod; printf 'package b\n\nfunc F() {}\n' > b.go; "$M" ask a | head -2; rm go.mod b.go

echo "## 5. must = [b, c] holds with b alone"
printf '[[rule]]\nsays = "a reaches b and c"\nfrom = "a"\nmust = ["b", "c"]\n' >> mitos.toml
"$M" rules; "$M" ask a --to c | head -1

echo "## 6. run exits 0 though no check reads b.txt"
mkdir -p "$T/run" && cd "$T/run" && git init -q -b main . && git config user.email a@b.invalid && git config user.name t
printf '[[check]]\nrun = "true"\nreads = ["a.txt"]\n' > mitos.toml; echo 1 > a.txt; echo 1 > b.txt; git add -A; git commit -qm x; sleep 2; echo two > a.txt; echo two > b.txt
"$M" run; echo "exit $?"
