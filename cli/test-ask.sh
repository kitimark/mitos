#!/usr/bin/env bash
# Tests of `mitos ask`, `mitos rules` and extensions, on two small projects: gRPC between three Go modules, and a
# company with a private bus. Needs Go. The reader for Go is built once, and that needs its module proxy.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
lake --dir "$here" build --wfail mitos Mitos Cli > /dev/null
bin=$here/.lake/build/bin/mitos
tmp=$(mktemp -d)
top=$tmp
trap 'rm -rf "$top"' EXIT
ok() { echo "ok: $1"; }
fail() { echo "FAIL: $1" >&2; sed 's/^/    /' "$tmp/out" >&2; exit 1; }
want() { local code=$1 name=$2 got=0; shift 2; "$@" > "$tmp/out" 2>&1 || got=$?; [ "$got" = "$code" ] || fail "$name: exit $got, not $code"; }
has() { grep -qF -- "$1" "$tmp/out" || fail "no \"$1\""; }
hasnt() { ! grep -qF -- "$1" "$tmp/out" || fail "there is \"$1\""; }
repo() { git init -q -b main . && git config user.name test && git config user.email test@example.invalid && git add -A && git commit -qm one; }

# gRPC. The client is in one module, the server in another, and the contract in a third.
shop() { cp -r "$here/../eval/oracle/trace/testdata/status/repos" "$tmp/shop"; cd "$tmp/shop"; repo; }
# A private bus, a file format of the company, and an extension in Lean for both.
acme() {
  cp -r "$here/examples/acme" "$tmp/acme"; cd "$tmp/acme"; mv go.mod.txt go.mod
  sed -i "s#^path = .*#path = \"$here\"#" tools/acme/lakefile.toml; repo
}

grpc() {
shop
want 0 "forward" "$bin" ask checkout.main --use grpc
has "COMPLETE"; has "operation mitos.status.v1.Status/Check"; has "=> status/internal/handler.Status.Check  status/internal/handler/status.go:13"; hasnt basket
want 0 "backward" "$bin" ask Status/Check --back --use grpc; has "checkout/cmd/checkout.ready  checkout/cmd/checkout/main.go:26"; has "checkout/cmd/checkout.main"
want 1 "a name of many things" "$bin" ask Check --use grpc; has "code:checkout/cmd/checkout.basket.Check"; has "operation:mitos.status.v1.Status/Check"
want 1 "no such name" "$bin" ask nope --use grpc; has "nothing is named nope"
want 1 "no wiring" "$bin" ask main; has "nothing says how this project is wired"
want 1 "an unknown wiring" "$bin" ask main --use soap; has "Mitos has grpc"
ok "gRPC across modules, in both directions, without a second function of the same name"
}

unknown() {
shop
sed -i 's/statusv1.RegisterStatusServer(server, &handler.Status{})/_ = handler.Status{}/; s/^\t"example.test\/contracts.*//' status/cmd/*/main.go
want 0 "no server" "$bin" ask checkout.main --use grpc; has "DEAD END"; has "! operation mitos.status.v1.Status/Check"; hasnt "=>"
git checkout -q .
sed -i 's/^func main() {/func start(s grpc.ServiceRegistrar, h statusv1.StatusServer) { statusv1.RegisterStatusServer(s, h) }\nfunc main() {/; s/statusv1.RegisterStatusServer(server, &handler/start(server, \&handler/' status/cmd/north/main.go
rm -r status/cmd/south
want 0 "a wrapper" "$bin" ask Status/Check --use grpc; has "status/internal/handler.Status.Check"
sed -i 's/start(server, /f := start; f(server, /' status/cmd/north/main.go
want 3 "a stored function" "$bin" ask Status/Check --use grpc; has "passes start on"
git checkout -q .
sed -i 's/Status_Check_FullMethodName, in/Status_Check_FullMethodName+in.String(), in/' contracts/gen/statusv1/status_grpc.pb.go
want 3 "a computed name" "$bin" ask checkout.main --use grpc; has "sends an operation whose name is computed"
git checkout -q .
echo 'func' >> status/internal/handler/status.go
want 3 "code that does not compile" "$bin" ask checkout.main --use grpc; has "does not compile"
git checkout -q .
ok "what the reader cannot know opens the answer, and an operation without a server is a dead end"
}

extension() {
acme
want 0 "through the bus" "$bin" ask "POST /checkout"
has "COMPLETE, given acme (proved)"; has "topic order.created"; has "=> billing.Service.Charge"
want 3 "a computed topic" "$bin" ask web.Refund; has "web/web.go:9 publishes to a topic that is computed"
want 3 "rules" "$bin" rules; has "[holds] a checkout is charged"; has "[not known] a refund never charges"
sed -i 's/"refund."+name/"refund.asked"/' web/web.go
want 0 "rules hold" "$bin" rules; has "[holds] a refund never charges"
sed -i 's/"refund.asked"/orders.Created/' web/web.go
want 1 "a broken rule" "$bin" rules; has "[BROKEN] a refund never charges"; has "-> order.created  web/web.go:9"
sed -i 's/Service.Charge/Service.Chrage/' mitos.toml
want 3 "a rule with a wrong name" "$bin" rules; has "nothing here is named Service.Chrage"
git checkout -q .
ok "an extension follows a private library and a private format, and rules are judged"
}

cheats() {
acme
e=tools/acme/Extension.lean
swap() { sed -i 's/some (r, c) => (\[⟨"runs", r, c,/some (r, c) => ([⟨"runs", c, r,/' $e; }
swap; want 1 "a wrong reader" "$bin" ask web.Refund; has "does not compile"; git checkout -q .
sed -i '/^  sound := by$/,/^  complete := by$/{/^  sound := by$/!{/^  complete := by$/!d}}; s/^  sound := by$/  sound := by sorry/' $e
want 1 "a proof that is not there" "$bin" ask "POST /checkout"; has "its proof rests on sorryAx"; git checkout -q .
sed -i 's/^def extension : Proved where/def proved : Proved where/; s/^def main := extension.main/def extension : Extension := proved.toExtension\ndef main := extension.main/' $e
sed -i '/^  sound := by$/,/^def extension/{/^def extension/!d}; s/^  Means := Means$/  Means := fun _ _ => True\n  sound := fun _ _ _ => trivial\n  complete := by sorry\n/' $e
want 0 "no proof" "$bin" ask "POST /checkout"; has "given acme (not proved)"; git checkout -q .
echo 'POST /pay' >> edge/shop.routes; want 3 "a line that is no route" "$bin" ask "POST /checkout"; has "no route: POST /pay"; git checkout -q .
sed -i 's/newCode := false/newCode := true/' $e; want 3 "new code" "$bin" ask "POST /checkout"; has 'nobody read `uses` in acme'; git checkout -q .
sed -i 's/follow = "handles"/follow = "hears"/' mitos.toml; want 1 "a relation without a wire" "$bin" ask web.Checkout; has 'reports `handles`, which no wire follows'; git checkout -q .
rm .gitignore; want 1 "build output that is not ignored" "$bin" ask web.Checkout; has "add \`.lake/\` to .gitignore"; git checkout -q .
ok "a wrong extension does not compile, a missing proof is refused, and an unproved one is named so"
}

hand() {
# Links by hand, with no reader at all.
mkdir "$tmp/hand"; cd "$tmp/hand"
printf '[[wire]]\nfrom = "job"\nfollow = "starts"\nto = "job"\n\n[[link]]\nrel = "starts"\nfrom = "nightly"\nto = "backup"\nat = "crontab"\n' > mitos.toml; repo
want 0 "by hand" "$bin" ask nightly; has "COMPLETE, given mitos.toml"; has "job backup  crontab"
sed -i 's/^at = /att = /' mitos.toml; want 1 "a wrong key" "$bin" ask nightly; has "unknown key att in a link"
want 0 "json" bash -c "git checkout -q . && '$bin' ask nightly --json"; python3 -c 'import json,sys; d=json.load(open(sys.argv[1])); assert d["complete"] and d["reached"][0]["name"] == "backup"' "$tmp/out" || fail json
ok "links that a person writes, wrong keys and JSON"
}

# The groups share nothing but the reader for Go, which is built first.
(tmp=$top/first; mkdir "$tmp"; shop; "$bin" ask checkout.main --use grpc > /dev/null)
pids=()
for g in grpc unknown extension cheats hand; do (tmp=$top/$g; mkdir "$tmp"; $g) & pids+=($!); done
bad=0; for p in "${pids[@]}"; do wait "$p" || bad=1; done
[ $bad = 0 ] && echo "5 groups passed"
exit $bad
