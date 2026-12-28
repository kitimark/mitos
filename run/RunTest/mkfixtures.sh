#!/usr/bin/env bash
# mkfixtures.sh <dir>: builds the suite's fixture repositories under <dir> and prints
# "<name> <commit>" for each, with a fixed author, committer and date so that ids are stable.
set -euo pipefail
dir=$1
contracts=$(cd "$(dirname "$0")/../../tests/contracts" && pwd)
export GIT_AUTHOR_NAME=fixture GIT_AUTHOR_EMAIL=fixture@example.com
export GIT_COMMITTER_NAME=fixture GIT_COMMITTER_EMAIL=fixture@example.com
export GIT_AUTHOR_DATE='2020-01-01T00:00:00Z' GIT_COMMITTER_DATE='2020-01-01T00:00:00Z'
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_SYSTEM=/dev/null

init() {
  git init -q "$dir/$1"
  cd "$dir/$1"
}
finish() {
  git add -A
  git commit -q -m fixture
  printf '%s %s\n' "$1" "$(git rev-parse HEAD)"
}

init web
cp "$contracts/web/go.mod" go.mod
printf 'require left-pad\nprovide web\n' > deps.toy
ln -s deps.toy link.toy
printf 'require \377\376\n' > bad.toy
printf 'require tab\n' > "$(printf 'a\tb.toy')"
printf 'require nl\n' > "$(printf 'a\nb.toy')"
printf 'require x\n' > "$(printf 'bad\377.toy')"
git add -A
git update-index --add --cacheinfo 160000,0123456789abcdef0123456789abcdef01234567,sub.toy
git commit -q -m fixture
printf '%s %s\n' web "$(git rev-parse HEAD)"

init sdk
cp "$contracts/sdk/go.mod" go.mod
finish sdk

init roles
mkdir -p examples vendor pkg/testdata _draft
printf 'package main\n\nimport "os"\n\nvar home = os.Getenv("HOME")\n' > server.go
for path in server_test.go examples/server.go health.pb.go \
  vendor/server.go pkg/testdata/server.go _draft/server.go; do
  cp server.go "$path"
done
finish roles

# An alias with the same text as the package: only the spans tell the two fields apart.
init alias
printf 'package main\n\nimport fmt "fmt"\n\nfunc main() { fmt.Println() }\n' > main.go
finish alias

init dup
printf 'x\n' > a
blob=$(git hash-object -w a)
bin=$(printf '%s' "$blob" | sed 's/../\\x&/g')
{
  printf '100644 a\0'; printf '%b' "$bin"
  printf '100644 a\0'; printf '%b' "$bin"
} > "$dir/tree.bin"
tree=$(git hash-object -t tree -w --literally "$dir/tree.bin")
commit=$(printf 'tree %s\nauthor fixture <fixture@example.com> 1577836800 +0000\ncommitter fixture <fixture@example.com> 1577836800 +0000\n\nfixture\n' "$tree" | git hash-object -t commit -w --stdin --literally)
git update-ref refs/heads/main "$commit"
printf '%s %s\n' dup "$commit"
