#!/usr/bin/env bash
# Runs `mitos` on small repositories, one for each suspected bug. Usage: checks-bugs.sh <mitos> <empty folder>
M=$1; T=$2; mkdir -p "$T"
tc=$(cat "$(dirname "$M")/../../../lean-toolchain")
new() { rm -rf "$T/$1"; mkdir -p "$T/$1/a/A" "$T/$1/b"; cd "$T/$1" || exit; git init -q -b main; git config user.email a@b; git config user.name a
  echo "$tc" > a/lean-toolchain; echo "$tc" > b/lean-toolchain; printf '.lake/\nlake-manifest.json\n' > .gitignore
  printf 'name = "a"\ndefaultTargets = ["A"]\n[[lean_lib]]\nname = "A"\n' > a/lakefile.toml
  printf 'name = "b"\ndefaultTargets = ["B"]\ntestDriver = "t"\n[[require]]\nname = "a"\npath = "../a"\n[[lean_lib]]\nname = "B"\n[[lean_exe]]\nname = "t"\nroot = "Test"\n' > b/lakefile.toml
  echo 'def a := 1' > a/A/Base.lean; echo 'import A.Base' > a/A.lean
  echo 'import A' > b/B.lean; printf 'import A\ndef main : IO UInt32 := return 1\n' > b/Test.lean; : > mitos.toml; }
row() { printf '[[check]]\nrun = "%s"\nwhen = "often"\n%s\n' "$1" "$2" >> mitos.toml; }
ok() { git add -A; git commit -qm x; }
show() { echo "=== $1"; shift; "$M" "$@"; echo "[exit $?]"; }

truth() { echo "--- the left-out command by itself:"; bash -c "$1" >/dev/null 2>&1; echo "[exit $?]"; }

new semicolon; printf 'exit 1\n' > tests.sh; chmod +x tests.sh; row "lake --dir a build"; row "lake --dir a build A; ./tests.sh"; ok; echo '--' >> a/A/Base.lean
show "1. 'build; tests' counts as a build only and is left out" checks; show "1" run; truth "lake --dir a build A; ./tests.sh"
new lint; row "lake --dir a build"; row "lake --dir a lint"; printf 'lintDriver = "l"\n%s\n[[lean_exe]]\nname = "l"\nroot = "Lint"\n' "$(cat a/lakefile.toml)" > a/lakefile.toml; echo 'def main : IO Unit := pure ()' > a/Lint.lean; ok; echo 'def broken : Nat := "x"' >> a/A/Base.lean
show "2. lake lint stands in for lake build" checks; show "2" run; truth "lake --dir a build"
new draft; rm mitos.toml; printf 'lintDriver = "l"\n%s\n[[lean_exe]]\nname = "l"\nroot = "Lint"\n' "$(cat a/lakefile.toml)" > lakefile.toml; rm -rf b a/lakefile.toml; mv a/* .; rmdir a; echo 'def main : IO Unit := pure ()' > Lint.lean; mkdir -p .github/workflows; printf 'jobs:\n  t:\n    steps:\n      - uses: leanprover/lean-action@v1\n' > .github/workflows/ci.yml; ok; "$M" setup >/dev/null; sed -i '/^draft = true/d; s/^skip = .*/skip = [".claude\/", "mitos.toml"]/' mitos.toml; ok; echo 'def broken : Nat := "x"' >> A/Base.lean
show "2b. ... in the table that mitos setup drafts for leanprover/lean-action" run; truth "lake build"
new true_; row "lake --dir a build"; row "lake --dir a build A --wfail || true"; ok; echo 'def broken : Nat := "x"' >> a/A/Base.lean
show "3. a check that never fails stands in" run; truth "lake --dir a build"
new config; row "lake --dir a build --wfail"; row "lake --dir b build A"; ok; echo '--' >> a/A/Base.lean; printf '[[require]]\nname = "z"\npath = "../z"\n' >> b/lakefile.toml
show "4. a changed lakefile that only the left-out check reads" run; truth "lake --dir b build A"
new two; row "lake --dir b build t"; row "lake --dir a build && lake --dir b test"; mkdir -p .github/workflows; printf 'jobs:\n  t:\n    steps:\n      - run: lake --dir a build && lake --dir b test\n' > .github/workflows/ci.yml; ok; echo '--' >> b/Test.lean
show "5. only the first command of a row counts" checks; show "5" run; truth "lake --dir a build && lake --dir b test"
new at; sed -i '/testDriver/d; /lean_exe/,$d' b/lakefile.toml; rm b/Test.lean; row "lake --dir b build"; row "lake --dir b build @a/A --wfail"; ok; echo 'theorem x : 1 = 2 := sorry' >> a/A/Base.lean
show "6. the target @a/A" run; truth "lake --dir b build @a/A --wfail"
new plus; row "lake --dir b build +A.Base"; ok
show "7. the target +A.Base of a required package" checks a/A/Base.lean; truth "lake --dir b build +A.Base"
new path; row "cd a && lake build A/Base.lean"; ok
show "8. the target A/Base.lean" checks a/A/Base.lean; truth "cd a && lake build A/Base.lean"; find a -name Base.olean
new checks_; mv a checks; sed -i 's#\.\./a#../checks#' b/lakefile.toml; echo 'import A.Base' > b/B.lean; echo 'import A' > b/Test.lean; row "lake --dir checks build A.Base"; row "lake --dir checks build A --wfail"; ok; echo '--' >> checks/A/Base.lean
show "9. a package in a folder named 'checks'" checks; mv checks c; sed -i 's#\.\./checks#../c#' b/lakefile.toml; sed -i 's/dir checks/dir c/' mitos.toml; show "9. the same in a folder named c" checks c/A/Base.lean
new toolchain; mv a/lean-toolchain lean-toolchain; row "lake --dir a build"; ok
show "10. lean-toolchain above the package" checks lean-toolchain
new both; row "lake --dir a build"; printf 'import Lake\nopen Lake DSL\npackage a\n@[default_target] lean_lib X\nlean_lib A\n' > a/lakefile.lean; echo 'import A.Other' > a/X.lean; echo > a/A/Other.lean; ok
show "11. both lakefile.lean and lakefile.toml" checks a/A/Other.lean; truth "lake --dir a build";  find a -name Other.olean
new name; sed -i 's/name = "a"/name = "aa"/' b/lakefile.toml; row "lake --dir b build aa/A"; ok
show "12. a package under the name of its require" checks a/A/Base.lean; (cd b; lake build aa/A 2>&1 | tail -3)
new ext; rm a/lakefile.toml; mkdir a/c; echo 'int f(void){return 0;}' > a/c/f.c; printf 'import Lake\nopen Lake DSL System\npackage a\ntarget f.o pkg : FilePath := do\n  buildO (pkg.buildDir / "f.o") (<- inputTextFile (pkg.dir / "c/f.c"))\n@[default_target] lean_lib A where\n  moreLinkObjs := #[f.o]\n' > a/lakefile.lean; row "lake --dir a build"; ok
show "13. a target that TOML cannot say" checks a/c/f.c; truth "lake --dir a build"; (cd a; lake translate-config toml /tmp/x$$.toml; cat /tmp/x$$.toml; rm /tmp/x$$.toml)
new gone; printf '[[require]]\nname = "z"\npath = "../z"\n' >> b/lakefile.toml; echo z/ >> .gitignore; mkdir -p z; printf 'name = "z"\n[[require]]\nname = "a"\npath = "../a"\n[[lean_lib]]\nname = "Z"\n' > z/lakefile.toml; echo "$tc" > z/lean-toolchain; echo 'import A' > z/Z.lean; echo 'import Z' > b/B.lean; row "lake --dir b build"; ok
show "14. a required package that Git ignores (files made by a generator, or a clone)" checks a/A/Base.lean; truth "lake --dir b build"; find a -name Base.olean
new checktest; row "lake --dir b build t"; row "lake --dir b check-test"; ok; echo 'def broken : Nat := "x"' >> b/Test.lean
show "15. lake check-test stands in for a build of the test driver" run; truth "lake --dir b build t"
