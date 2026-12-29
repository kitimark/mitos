# mitos uses says COMPLETE although a test uses the function, if a `!` is before the name. Usage: bash bug-not.sh <mitos> <new folder>
set -e
M=$1; mkdir -p "$2"; cd "$2"; git init -q .; git config user.email a@b; git config user.name a
printf 'module x\n\ngo 1.24\n' > go.mod
printf 'use = ["grpc"]\n' > mitos.toml
printf 'package main\n\nfunc Ready() bool { return true }\n\nfunc main() { Ready() }\n' > main.go
printf 'package main\n\nimport "testing"\n\nfunc TestA(t *testing.T) {\n\tif !Ready() {\n\t\tt.Fatal()\n\t}\n}\n' > main_test.go
git add -A; git commit -qm a
echo "--- with '!Ready()' in main_test.go"; "$M" uses Ready || echo "exit $?"
sed -i 's/!Ready()/Ready() == false/' main_test.go; git commit -qam b
echo "--- with 'Ready() == false'"; "$M" uses Ready || echo "exit $?"
