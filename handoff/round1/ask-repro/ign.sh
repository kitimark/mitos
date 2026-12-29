M=/home/user/mitos/.claude/worktrees/agent-a72b5e6b47db9edf2/cli/.lake/build/bin/mitos
rm -rf ign; mkdir -p ign/gen && cd ign && git init -q
printf 'module x\ngo 1.24\n' > go.mod
echo 'gen/' > .gitignore; echo 'use = ["grpc"]' > mitos.toml
printf 'package main\n\nimport "x/gen"\n\nfunc main() { gen.Run() }\n' > main.go
printf 'package gen\n\nfunc Run() {}\n' > gen/gen.go
git add -A; git -c user.name=t -c user.email=t@e commit -qm t
$M ask main; echo "exit $?"
printf 'package gen\n\nfunc Run() { other() }\nfunc other() {}\n' > gen/gen.go
echo "-- after the ignored file changed"; $M ask main; echo "exit $?"
rm -rf .git/mitos-read; echo "-- cache removed"; $M ask main; echo "exit $?"
echo; echo "=== replace to a folder outside"
cd ..; rm -rf out1; mkdir -p out1/lib out1/app; cd out1
printf 'module lib\ngo 1.24\n' > lib/go.mod; printf 'package lib\n\ntype T struct{}\n\nfunc (T) Go(f func()) { f() }\n\nfunc Run(f interface{ A() }) { f.A() }\n' > lib/lib.go
cd app; git init -q;  printf 'module x\ngo 1.24\nrequire lib v0.0.0\nreplace lib => ../lib\n' > go.mod;echo 'use = ["grpc"]' > mitos.toml
printf 'package main\n\nimport "lib"\n\ntype V struct{}\n\nfunc (V) A() {}\nfunc (V) B() {}\n\nfunc main() { lib.Run(V{}) }\n' > main.go
git add -A; git -c user.name=t -c user.email=t@e commit -qm t
$M ask main; echo "exit $?"
printf 'package lib\n\nfunc Run(f interface{ A(); B() }) { f.A(); f.B() }\n' > ../lib/lib.go
echo "-- after the outside file changed"; $M ask main; echo "exit $?"
rm -rf .git/mitos-read; echo "-- cache removed"; $M ask main; echo "exit $?"
