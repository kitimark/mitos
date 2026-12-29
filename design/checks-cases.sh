#!/usr/bin/env bash
# Small Lake projects, each with one fact that `mitos checks <file>` or the loader of mitos.toml must not lose silently.
# usage: checks-cases.sh <mitos> <empty folder>. A case is right if the row is named, or the answer is OPEN or an error.
# The first group is from the table of bugs. The second group ("new") was written after the design, to look for bugs that nobody listed.
M=$1; T=$2; mkdir -p "$T"; tc=$(cat "$(dirname "$M")/../../../lean-toolchain"); export GIT_CONFIG_GLOBAL=/dev/null
case_() { # name, changed file, run of the row; the script that changes the default project is on stdin
  local name=$1 file=$2 run=$3 d=$T/$1; mkdir -p "$d/a/A" "$d/b"; cd "$d" || exit; git init -q; git config user.email a@b; git config user.name a
  echo "$tc" > a/lean-toolchain; echo "$tc" > b/lean-toolchain; printf '.lake/\n' > .gitignore
  printf 'name = "a"\ndefaultTargets = ["A"]\n[[lean_lib]]\nname = "A"\n' > a/lakefile.toml
  printf 'name = "b"\ndefaultTargets = ["B"]\n[[require]]\nname = "a"\npath = "../a"\n[[lean_lib]]\nname = "B"\n' > b/lakefile.toml
  echo 'def a := 1' > a/A/Base.lean; echo 'import A.Base' > a/A.lean; echo 'def b := 1' > b/B.lean
  # The other row reads the file, so that an answer is COMPLETE if the first row is lost.
  printf '[[check]]\nrun = "%s"\n[[check]]\nrun = "./reads.sh"\nreads = ["**"]\n' "$run" > mitos.toml; : > reads.sh
  source /dev/stdin; git add -A; git commit -qm x
  out=$("$M" checks "$file" 2>&1); first=$(grep -m1 -E '^(COMPLETE|OPEN|mitos: )' <<<"$out" | cut -c1-110)
  if grep -q '^COMPLETE' <<<"$out" && ! grep -qF "] $run" <<<"$out"; then echo "WRONG  $name: COMPLETE without \`$run\`"; else echo "right  $name: $first"; fi; }
case_ K8-other-package a/A/Base.lean 'lake --dir b build @a/A' <<<'' &
case_ K8-module-of-required a/A/Base.lean 'lake --dir b build +A.Base' <<<'' &
case_ K8-path a/A/Base.lean 'cd a && lake build A/Base.lean' <<<'' &
case_ K9-both-lakefiles a/A/Other.lean 'lake --dir a build' <<<$'printf "import Lake\nopen Lake DSL\npackage a\n@[default_target] lean_lib X\nlean_lib A\n" > a/lakefile.lean; echo "import A.Other" > a/X.lean; echo > a/A/Other.lean' &
case_ K9-target-in-lean a/c/f.c 'lake --dir a build' <<<$'rm a/lakefile.toml; mkdir a/c; echo "int f(void){return 0;}" > a/c/f.c; printf "import Lake\nopen Lake DSL System\npackage a\n@[default_target] target f.o pkg : FilePath := do\n  buildO (pkg.buildDir / \\"f.o\\") (<- inputTextFile (pkg.dir / \\"c/f.c\\"))\nlean_lib A\n" > a/lakefile.lean' &
# A value of the wrong kind in mitos.toml. Right is an error that names the key.
wrong_() { local d=$T/$1; mkdir -p "$d"; cd "$d" || exit; git init -q; printf '%b' "$2" > mitos.toml; out=$("$M" ask x --use lean 2>&1); if grep -q "$3" <<<"$out"; then echo "right  $1: $(head -1 <<<"$out" | cut -c1-90)"; else echo "WRONG  $1: not a word about \`$3\`"; fi; }
wrong_ C1-one-bracket '[link]\nrel = "states"\nfrom = "a"\nto = "b"\n' '`link`' &
wrong_ C1-back-is-a-text '[[wire]]\nfrom = "a"\nfollow = "r"\nto = "b"\nback = "true"\n' '`back`' &
wrong_ C1-number-in-never '[[rule]]\nsays = "s"\nfrom = "a"\nnever = ["b", 5]\n' '`never`' &
wait
# The same for the keys of `mitos checks`: right is an error that names the key.
slip_() { local d=$T/$1; mkdir -p "$d"; cd "$d" || exit; git init -q; echo "$tc" > lean-toolchain; echo 'name = "a"' > lakefile.toml; echo > A.lean; printf '%b' "$2" > mitos.toml; git add -A; git -c user.name=a -c user.email=a@b commit -qm x; out=$("$M" checks A.lean 2>&1); if grep -q "$3.* has to be" <<<"$out"; then echo "right  $1: $(head -1 <<<"$out" | cut -c1-90)"; else echo "WRONG  $1: $(head -1 <<<"$out" | cut -c1-60), and not a word about \`$3\`"; fi; }
slip_ new-pr-is-a-text '[[check]]\nrun = "a"\nreads = ["**"]\npr = "false"\n' pr &
slip_ new-number-in-reads '[[check]]\nrun = "a"\nreads = ["**", 5]\n' reads &
slip_ new-skip-has-a-table 'skip = [{ path = "A.lean" }]\n[[check]]\nrun = "a"\nreads = ["**"]\n' skip &
case_ new-extraDepTargets a/c/f.c 'lake --dir a build' <<<$'rm a/lakefile.toml; mkdir a/c; echo "int f(void){return 0;}" > a/c/f.c; printf "import Lake\nopen Lake DSL System\npackage a where\n  extraDepTargets := #[\\`f.o]\ntarget f.o pkg : FilePath := do\n  buildO (pkg.buildDir / \\"f.o\\") (<- inputTextFile (pkg.dir / \\"c/f.c\\"))\n@[default_target] lean_lib A\n" > a/lakefile.lean' &
case_ new-needs-of-a-package a/A/Base.lean 'lake --dir b build B' <<<$'printf "needs = [\\"@a/A\\"]\n" >> b/lakefile.toml' &
case_ new-test-driver-of-a-package a/T.lean 'lake --dir b test' <<<$'{ echo "testDriver = \\"a/t\\""; cat b/lakefile.toml; } > l; mv l b/lakefile.toml; printf "[[lean_exe]]\nname = \\"t\\"\nroot = \\"T\\"\n" >> a/lakefile.toml; echo "def main : IO Unit := pure ()" > a/T.lean' &
case_ new-default-module a/A/Base.lean 'lake --dir a build' <<<$'sed -i "s/^defaultTargets.*/defaultTargets = [\\"+A.Base\\"]/" a/lakefile.toml' &
case_ new-build-of-at-package a/A/Base.lean 'lake --dir b build @a' <<<'' &
case_ new-git-subdir-dep a/A/Base.lean 'lake --dir b build' <<<$'printf "name = \\"b\\"\ndefaultTargets = [\\"B\\"]\n[[require]]\nname = \\"a\\"\nsource = {type = \\"path\\", dir = \\"../a\\"}\n[[lean_lib]]\nname = \\"B\\"\n" > b/lakefile.toml; echo "import A" > b/B.lean' &
wait
