#!/bin/sh
# bugs.sh <mitos> <empty folder> <lean-toolchain file>: each case is a small project of its own, with the true answer after WANT.
M=$1; T=$2; C=$3
new() { mkdir -p "$T/$1/Toy"; cd "$T/$1" || exit 1; git init -q; cp "$C" lean-toolchain; echo .lake/ > .gitignore; echo 'use = ["lean"]' > mitos.toml
  printf 'name = "toy"\ndefaultTargets = ["Toy"]\n[[lean_lib]]\nname = "Toy"\nglobs = ["Toy.+"]\n' > lakefile.toml; }
ask() { echo "== $1 | WANT $2"; shift 2; "$M" "$@" 2>&1 | grep -vE '^mitos: building|^$'; }

new R1; printf 'import Lean\nopen Lean\ndef size : Nat := 3\nelab "sizeText" : term => return mkStrLit (toString size)\n' > Toy/A.lean
printf 'import Toy.A\ndef text : String := sizeText\ntheorem text_eq : text = "3" := rfl\n' > Toy/B.lean; lake build > log 2>&1 || cat log
ask "R1 a value that an elaborator computes: size leads to text" "YES or OPEN" ask size --to text_eq
ask "R1 the same, who rests on size" "text, or OPEN" ask size --back
sed -i 's/Nat := 3/Nat := 4/' Toy/A.lean; echo "-- with size = 4:"; lake build 2>&1 | grep -m1 'error: '

mkdir -p "$T/R2"; cd "$T/R2" || exit 1; git init -q; printf 'module m\ngo 1.24\n' > go.mod
printf 'package main\n\nconst limit = 3\n\ntype box struct{ size int }\n\nfunc down(n int) int {\n\tif n == 0 {\n\t\treturn limit\n\t}\n\treturn down(n - 1)\n}\n\nfunc main() { println(down(box{2}.size)) }\n' > main.go
ask "R2 a function that calls itself" "down at line 11 too, since a new signature has to change it" uses down --use grpc
ask "R3 a constant of Go" "used at line 9, or 'constants are not followed'" uses limit --use grpc
ask "R3 a type of Go" "used at line 14, or 'types are not followed'" uses box --use grpc
