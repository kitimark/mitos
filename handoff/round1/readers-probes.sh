#!/bin/sh
# Each probe makes a fresh project in a folder of its own and asks `mitos` once. It removes nothing.
#     sh readers-probes.sh <checkout with cli built> <empty folder>
# lean, lake, go, node and npm on PATH. The word after `WANT` is the true answer.
W=$1; T=$2; M=$W/cli/.lake/build/bin/mitos; export XDG_CACHE_HOME=$T/cache
commit() { git init -q; git add -A; git -c user.name=t -c user.email=t@e.invalid commit -qm a; }
toy() { # toy <name>: a built Lean project
  mkdir -p "$T/$1/Toy" "$T/$1/cases"; cd "$T/$1" || exit 1
  cp "$W/cli/lean-toolchain" .; printf '.lake/\nlake-manifest.json\n' > .gitignore; echo 'use = ["lean"]' > mitos.toml
  printf 'name = "toy"\ndefaultTargets = ["Toy"]\n[[lean_lib]]\nname = "Toy"\nglobs = ["Toy.+"]\n' > lakefile.toml
  printf 'def alone : Nat := 7\nstructure Tag where\n  id : Nat\ninstance : Inhabited Tag := ⟨⟨1⟩⟩\n' > Toy/Base.lean; }
ask() { commit; echo "== $1 | WANT $2"; shift 2; "$M" ask "$@" 2>&1 | grep -E '^(COMPLETE|OPEN|mitos:)|^  \?'; }
build() { lake build > build.log 2>&1 || cat build.log; }

toy L1; build; echo 'import Toy.Base' > cases/01-mid.lean; printf 'import cases.«01-mid»\n#guard alone == 7\n' > cases/Far.lean
ask "L1 a module with a quoted name between two files that are not built" OPEN alone --back
toy L2
printf 'import Toy.Base\nnamespace K\ndef two : Inhabited Tag := ⟨⟨2⟩⟩\nend K\nopen K in attribute [instance] two\n' > Toy/R.lean; printf 'import Toy.R\n#guard (default : Tag).id == 2\n' > Toy/Use.lean; build
ask "L2a open K in attribute [instance]" OPEN K.two --back
toy L2b; printf 'import Toy.Base\nnamespace K\ndef two : Inhabited Tag := ⟨⟨2⟩⟩\n\nend K\nnamespace K\n  attribute [instance] two\nend K\n' > Toy/R.lean; printf 'import Toy.R\n#guard (default : Tag).id == 2\n' > Toy/Use.lean; build
ask "L2b an attribute command that is indented in a namespace" OPEN K.two --back
toy L2c; printf 'import Toy.Base\nnamespace K\ndef two : Nat := 2\n\nend K\nnamespace K\n  macro "zwei" : term => `(K.two)\nend K\n' > Toy/R.lean; build; printf 'import Toy.R\n#guard zwei == 2\n' > cases/U.lean
ask "L2c a macro that is indented in a namespace" OPEN K.two --back
toy L3; build; printf 'import Toy.Base\ndef strip (s : String) : String := s!"{s.replace "/-" ""}"\n#guard alone == 7\n' > cases/U.lean
ask "L3 a comment sign in a text in a text" OPEN alone --back
toy L4; printf "import Toy.Base\ndef a' : Nat := 1\ndef b' : Nat := 2\ninstance : SDiff Nat := ⟨Nat.sub⟩\n" > Toy/R.lean; build; printf "import Toy.R\n#eval a'\\\\b'\n" > cases/U.lean
ask "L4 a'\\b' without spaces" OPEN "b'" --back
toy L5; build; echo 'cases/Gen.lean' >> .gitignore; echo 'import Toy.Base' > cases/Gen.lean; printf 'import cases.Gen\n#guard alone == 7\n' > cases/Far.lean
ask "L5 a file that Git ignores between two files" OPEN alone --back
toy L6; build; echo 'def x := 1' > Gone.lean; commit; mv Gone.lean .lake/; echo "== L6 a deleted file | WANT COMPLETE"; "$M" ask alone --back | grep -E '^(COMPLETE|OPEN)|^  \?'
toy L7; mkdir sub; printf '\n[[lean_lib]]\nname = "Lone"\nsrcDir = "sub"\n' >> lakefile.toml; sed -i 's/\["Toy"\]/["Toy","Lone"]/' lakefile.toml; echo 'def lone : Nat := 7' > sub/Lone.lean; echo '#guard 1 == 1' > Lone.lean; build
ask "L7 a file with the same end as a built one" "one name" lone --back
web() { mkdir -p "$T/$1/web"; cd "$T/$1" || exit 1; echo 'use = ["grpc"]' > mitos.toml; echo '{ "compilerOptions": { "strict": true, "target": "es2022", "types": [] } }' > web/tsconfig.json
  printf '%s\n' 'export class Store { get() { return 1; } put() { return 2; } }' "$2" 'export function two(y: any, k: "get" | "put") { return y[k](); }' > web/a.ts; }
web T0 'export function one(x: any) { return x["got"](); }'; ask "T0 control" OPEN Store.get --back
web T1 'export function one(x: any) { return x["get put"](); }'; ask "T1 a key with a space" OPEN Store.get --back
web T2 'export function one(x: any) { return x["get or put"](); }'; ask "T2 a key with ' or '" OPEN Store.get --back
cp -r "$W/cli/examples/acme" "$T/P1"; cd "$T/P1" || exit 1; mv go.mod.txt go.mod; mkdir tools/fork; cp -r "$W/cli/Mitos" "$W/cli/lean-toolchain" tools/fork/
printf 'name = "mitos-cli"\nrequiresModuleSystem = true\n[leanOptions]\nautoImplicit = false\n[[lean_lib]]\nname = "Mitos"\nglobs = ["Mitos.+"]\n' > tools/fork/lakefile.toml
sed -i 's#path = "../../../.."#path = "../fork"#' tools/acme/lakefile.toml; sed -i 's/^  p.holes.map (fun h =>/  ([] : List Hole).map (fun h =>/' tools/fork/Mitos/Extension.lean
ask "P1 a fork of Mitos that prints no hole, beside a proved extension" "refused, or OPEN" web.Refund
