M=/home/user/mitos/.claude/worktrees/agent-a72b5e6b47db9edf2/cli/.lake/build/bin/mitos
S=$PWD/subm; rm -rf $S; mkdir -p $S/lib $S/app; cd $S/lib; g(){ git -c user.name=t -c user.email=t@e -c protocol.file.allow=always "$@"; }
git init -q; printf 'module lib\ngo 1.24\n' > go.mod; printf 'package lib\n\nfunc Run() {}\n' > lib.go; g add -A; g commit -qm t
cd ../app; git init -q;  printf 'module x\ngo 1.24\nrequire lib v0.0.0\nreplace lib => ./lib\n' > go.mod;echo 'use = ["grpc"]' > mitos.toml
printf 'package main\n\nimport "lib"\n\nfunc main() { lib.Run() }\n' > main.go; g submodule --quiet add ../lib lib; g add -A; g commit -qm t
$M ask main; printf 'package lib\n\nfunc Run() { More() }\nfunc More() {}\n' > lib/lib.go; echo "-- changed in the submodule"; $M ask main;  rm -rf .git/mitos-read; echo "-- cache removed"; $M ask main
