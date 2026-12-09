#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
script=$root/.github/scripts/run-boundary.sh
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
base=$work/base
tree=$work/tree

fail() { printf 'FAIL %s\n' "$*" >&2; exit 1; }
package() {
  mkdir -p "$1"
  cp "$root/lean-toolchain" "$1/lean-toolchain"
  printf 'name = "%s"\ndefaultTargets = ["%s"]\npackagesDir = "%s"\n' "$2" "$3" "$4" > "$1/lakefile.toml"
}
add_require() {
  printf '\n[[require]]\nname = "%s"\npath = "%s"\n' "$2" "$3" >> "$1/lakefile.toml"
}

mkdir -p "$base"
cp "$root/lean-toolchain" "$base/lean-toolchain"
package "$base/core" mitos-core Core .lake/packages
printf '\n[[lean_lib]]\nname = "Core"\n' >> "$base/core/lakefile.toml"
echo 'def core : Nat := 1' > "$base/core/Core.lean"
package "$base/examples/acme" acme Sample ../../core/.lake/packages
add_require "$base/examples/acme" mitos-core ../../core
printf '\n[[lean_lib]]\nname = "Sample"\n' >> "$base/examples/acme/lakefile.toml"
echo 'def sample : Nat := 7' > "$base/examples/acme/Sample.lean"
echo 'a fixture' > "$base/examples/sample.txt"
package "$base/eval/x" x X ../../core/.lake/packages
add_require "$base/eval/x" acme ../../examples/acme
printf '\n[[lean_lib]]\nname = "X"\n' >> "$base/eval/x/lakefile.toml"
printf 'import Sample\n\ndef x : Nat := sample\n' > "$base/eval/x/X.lean"
package "$base/run" mitos-run mitos-run ../core/.lake/packages
add_require "$base/run" mitos-core ../core
printf '\n[[lean_exe]]\nname = "mitos-run"\nroot = "Main"\n' >> "$base/run/lakefile.toml"
printf 'import Core\n\ndef main : IO UInt32 := return 0\n' > "$base/run/Main.lean"
lake --dir "$base/core" build
lake --dir "$base/run" build

lakefile=$tree/run/lakefile.toml
manifest=$tree/run/lake-manifest.json
fresh() { rm -rf "$tree"; cp -a "$base" "$tree"; }
check_result() {
  local status=0
  "$script" "$tree" "${@:4}" > "$work/out" 2>&1 || status=$?
  if [ "$status" -ne "$1" ] || { [ -n "$3" ] && ! grep -Fq -- "$3" "$work/out"; }; then
    cat "$work/out" >&2
    fail "$2: exit $status, expected $1 and '$3'"
  fi
}
check() {
  check_result "$@"
  cmp "$base/examples/sample.txt" "$tree/examples/sample.txt" || fail "$2: examples/ was not restored"
  if compgen -G "$tree/.lake/run-boundary.*" >/dev/null; then fail "$2: leftover hold folder"; fi
  printf 'ok   %s\n' "$2"
}
reject() { check 1 "$1" "$2"; }
change_manifest() { jq "$1" "$base/run/lake-manifest.json" > "$manifest"; }
set_defaults() { sed -i "s/^defaultTargets = .*/defaultTargets = $1/" "$lakefile"; }
add_lib() { printf '\n[[lean_lib]]\nname = "%s"\n' "$1" >> "$lakefile"; }
relist() { rm "$manifest"; lake --dir "$tree/run" build; }
lake_refuses_dependency() {
  if lake --dir "$tree/run" build > "$work/lake.log" 2>&1; then
    fail "Lake built a project with unlisted dependency '$1'"
  fi
  grep -Fq "dependency '$1' not in manifest" "$work/lake.log" || { cat "$work/lake.log" >&2; fail "Lake failed for another reason"; }
}

fresh
check 0 'B1 core-only runner builds' 'ok   run/'
cmp "$base/run/lake-manifest.json" "$manifest" || fail 'B1: manifest changed'
fresh
add_require "$tree/run" acme ../examples/acme
relist
jq -e 'any(.packages[]; .name == "acme")' "$manifest" >/dev/null
reject 'B2a declared dependency on acme with updated manifest' 'has require ='
fresh
add_require "$tree/run" acme ../examples/acme
lake_refuses_dependency acme
reject 'B2b declared dependency on acme with committed manifest' 'has require ='
fresh
add_require "$tree/run" x ../eval/x
relist
reject 'B3 indirect dependency on acme' 'has require ='
fresh
add_lib Sample
set_defaults '["mitos-run", "Sample"]'
echo 'srcDir = "../examples/acme"' >> "$lakefile"
reject 'B4 library with another source directory' 'the key "srcDir"'
fresh
ln -s ../examples/sample.txt "$tree/run/sample.txt"
reject 'B5 linked sample file' 'run/sample.txt is a symbolic link'
fresh
touch "$tree/run/lakefile.lean"
reject 'B6 second configuration file' 'run/lakefile.lean runs code'
package "$work/dep" dep Dep .lake/packages
printf '\n[[lean_lib]]\nname = "Dep"\n' >> "$work/dep/lakefile.toml"
echo 'def dep : Nat := 1' > "$work/dep/Dep.lean"
git init -q -b main "$work/dep"
git -C "$work/dep" add .
git -C "$work/dep" -c user.name=fixture -c user.email=fixture@example.invalid commit -qm fixture
rev=$(git -C "$work/dep" rev-parse HEAD)
dep=$(jq -nc --arg url "$work/dep" --arg rev "$rev" '{type: "git", name: "dep", $url, $rev, subDir: null, scope: "", manifestFile: "lake-manifest.json", inputRev: "main", configFile: "lakefile.toml"}')
fresh
change_manifest ".packages += [$dep + {inherited: true}]"
reject 'B7 an extra git package' 'the git packages core/lake-manifest.json pins'
fresh
printf 'import Core\n\ndef sample := include_str "../examples/sample.txt"\n\ndef main : IO UInt32 := return 0\n' > "$tree/run/Main.lean"
lake --dir "$tree/run" build
reject 'B8 a required example input with previous build outputs' 'does not build'
fresh
echo 'def main : IO UInt32 := return "no"' > "$tree/run/Main.lean"
reject 'B9 build errors propagate' 'does not build'
fresh
change_manifest '.packagesDir = "../examples/acme/.lake/packages"'
reject 'B10 incorrect manifest packages directory' 'packagesDir ../core/.lake/packages'
fresh
mkdir -p "$tree/.lake/run-boundary.left/examples"
check_result 1 'B11 leftover hold folder' 'an earlier run left examples/ moved aside'
[ -d "$tree/.lake/run-boundary.left/examples" ] || fail 'B11: hold folder moved'
cmp "$base/examples/sample.txt" "$tree/examples/sample.txt" || fail 'B11: tree changed'
echo 'ok   B11 an earlier hold folder stays in place'
fresh
rm "$manifest"
reject 'B12 missing manifest' 'run/lake-manifest.json is missing'
for file in run/lakefile.toml run/lake-manifest.json core/lake-manifest.json; do
  for kind in symlink directory; do
    fresh
    mv "$tree/$file" "$tree/$file.regular"
    case $kind in
      symlink) ln -s "${file##*/}.regular" "$tree/$file" ;;
      directory) mkdir "$tree/$file" ;;
    esac
    message="$file is missing or is not a regular file"
    reject "B12 $file is a $kind" "$message"
    grep -Fxq -- "::error::run-boundary.sh: $message" "$work/out" || fail "B12: wrong refusal for $file ($kind)"
  done
done
fresh
mv "$tree/run" "$tree/runner"
ln -s runner "$tree/run"
reject 'B13 linked project root' 'run/ is missing or is a symlink'
fresh
check 2 'B14 extra argument' 'usage:' extra
fresh
printf '\n' >> "$tree/run/lean-toolchain"
lake --dir "$tree/run" build
reject 'B15 different toolchain' 'run/lean-toolchain differs'
fresh
printf '\n[[require]]\nname = "other"\ngit = "../other"\nrev = "main"\n' >> "$lakefile"
lake_refuses_dependency other
reject 'B16 git requirement' 'has require ='
fresh
add_lib Extra
echo 'def extra : Nat := 0' > "$tree/run/Extra.lean"
reject 'B17 omitted library' 'leaves ["Extra"] out of defaultTargets'
set_defaults '["mitos-run", "Extra"]'
echo 'roots = ["Extra"]' >> "$lakefile"
check 0 'B17 control: listed library' 'ok   run/'
fresh
printf '\n[[lean_exe]]\nname = "more"\nroot = "More"\n' >> "$lakefile"
echo 'def main : IO Unit := pure ()' > "$tree/run/More.lean"
reject 'B18 omitted executable' 'leaves ["more"] out of defaultTargets'
set_defaults '["mitos-run", "more"]'
echo 'supportInterpreter = false' >> "$lakefile"
printf '\n[leanOptions]\nwarningAsError = true\nautoImplicit = false\nrelaxedAutoImplicit = false\n' >> "$lakefile"
check 0 'B18 control: listed executable' 'ok   run/'
fresh
sed -i '/^defaultTargets = /d' "$lakefile"
reject 'B19 missing default targets' 'has no defaultTargets, or an empty one'
fresh
set_defaults '[]'
reject 'B20 empty default targets' 'has no defaultTargets, or an empty one'
fresh
sed -i '1a lean_lib = "Sample"' "$lakefile"
reject 'B21 target table has invalid type' 'not a [[lean_lib]] table with a string name'
fresh
ln -s ../core "$tree/run/extra"
reject 'B22 linked directory' 'run/extra is a symbolic link'
fresh
ln -s Main.lean "$tree/run/Alias.lean"
reject 'B23 internal file link' 'run/Alias.lean is a symbolic link'
fresh
ln -sf ../lean-toolchain "$tree/run/lean-toolchain"
reject 'B24 linked toolchain' 'run/lean-toolchain is a symbolic link'
real_lake=$(command -v lake)
export real_lake
mkdir "$work/rewrite"
cat > "$work/rewrite/lake" <<'SHIM'
#!/usr/bin/env bash
"$real_lake" "$@" || exit
echo >> run/lake-manifest.json
SHIM
chmod +x "$work/rewrite/lake"
fresh
PATH="$work/rewrite:$PATH" reject 'B25 build rewrites manifest' 'the build changed run/lake-manifest.json'
fresh
change_manifest '(.packages[] | select(.type == "path") | .configFile) = "other.toml"'
reject 'B26 changed core configuration file' 'each entry field for field'
fresh
jq ".packages += [$dep + {inherited: false}]" "$base/core/lake-manifest.json" > "$tree/core/lake-manifest.json"
change_manifest ".packages += [$dep + {inherited: true}]"
check 0 'B27 control: same git pin in both manifests' 'ok   run/'
change_manifest ".packages += [$dep + {inherited: true, configFile: \"other.toml\"}]"
reject 'B27 changed git configuration file' 'each entry field for field'
fresh
add_require "$tree/run" acme ../examples/acme
relist
cp "$base/run/lakefile.toml" "$lakefile"
reject 'B28 extra indexed path package' 'may list only «mitos-core» at ../core'
fresh
add_lib Extra
set_defaults '["mitos-run", "Extra"]'
echo 'srcDir = "../fixture"' >> "$lakefile"
reject 'B29 external source directory' 'the key "srcDir"'
fresh
add_lib Extra
set_defaults '["mitos-run", "Extra"]'
echo 'globs = ["Extra.+"]' >> "$lakefile"
reject 'B30 library glob configuration' 'the key "globs"'
fresh
sed -i 's|path = "../core"|path = "../examples/acme"|' "$lakefile"
reject 'B31 wrong core path' 'has require ='
fresh
add_require "$tree/run" mitos-core ../core
reject 'B32 duplicate core require' 'has require ='
fresh
sed -i 's|packagesDir = .*|packagesDir = "deps"|' "$lakefile"
reject 'B33 wrong lakefile package directory' 'packagesDir = "deps"'
fresh
sed -i '1a buildDir = "build"' "$lakefile"
reject 'B34 configured build directory' 'the key "buildDir"'
fresh
printf '\n[[input_file]]\nname = "sample"\npath = "sample.txt"\n' >> "$lakefile"
reject 'B35 input file target' 'the key "input_file"'
fresh
sed -i '1a unknown = true' "$lakefile"
reject 'B36 unknown top-level key' 'the key "unknown"'
fresh
add_lib Extra
set_defaults '["mitos-run", "Extra"]'
echo 'roots = ["invalid/root"]' >> "$lakefile"
reject 'B37 invalid library root' 'roots = ["invalid/root"]'
fresh
mkfifo "$tree/run/pipe"
reject 'B38 named pipe' 'run/pipe is not a regular file or a directory'
fresh
mkdir -p "$tree/run/.lake"
touch "$tree/run/.lake/tracked"
git init -q "$tree"
git -C "$tree" add -f run/.lake/tracked
reject 'B39 tracked build artifact' 'git tracks run/.lake/tracked'
fresh
cat "$base/run/lake-manifest.json" >> "$manifest"
reject 'B40 multiple manifest documents' 'is not one JSON document'
fresh
mkdir "$work/recreate"
cat > "$work/recreate/lake" <<'SHIM'
#!/usr/bin/env bash
"$real_lake" "$@" || exit
mkdir examples
SHIM
chmod +x "$work/recreate/lake"
PATH="$work/recreate:$PATH" check_result 1 'B41 recreated examples directory' 'the build made a new examples/'
held=("$tree"/.lake/run-boundary.*/examples/sample.txt)
cmp "$base/examples/sample.txt" "${held[0]}" || fail 'B41: held examples lost'
[ ! -e "$tree/examples/examples" ] || fail 'B41: examples nested under new tree'
echo 'ok   B41 recreated directory leaves the original in its hold folder'
fresh
set_defaults '["mitos-run", "Extra"]'
reject 'B42 unknown default target' 'the defaultTargets entry "Extra"'

fresh
sed -i 's/root = "Main"/root = "invalid root"/' "$lakefile"
reject 'B43 invalid executable root' 'root = "invalid root"'
fresh
sed -i '/^root = "Main"/d' "$lakefile"
reject 'B44 missing executable root' 'with no root'
fresh
printf '\n[leanOptions]\nunknown = true\n' >> "$lakefile"
reject 'B45 unknown Lean option' 'the Lean option "unknown"'
fresh
sed -i '1s/mitos-run/other/' "$lakefile"
reject 'B46 incorrect package name' 'name = "other"'
fresh
echo 'supportInterpreter = "false"' >> "$lakefile"
reject 'B47 nonboolean supportInterpreter' 'supportInterpreter = "false"'
fresh
sed -i '/^\[\[lean_exe\]\]$/,+1s/name = "mitos-run"/name = "invalid name"/' "$lakefile"
reject 'B48 invalid executable name' 'name = "invalid name"'
fresh
add_lib "invalid name"
reject 'B49 invalid library name' 'name = "invalid name"'
fresh
printf '\n[leanOptions]\nwarningAsError = "true"\n' >> "$lakefile"
reject 'B50 nonboolean Lean option' 'the Lean option "warningAsError"'
fresh
echo '[leanOptions' >> "$lakefile"
reject 'B51 malformed TOML' 'is not TOML'
fresh
sed -i '1a leanOptions = "warningAsError"' "$lakefile"
reject 'B52 options table has invalid type' 'leanOptions ='
fresh
mv "$tree/examples" "$tree/samples"
ln -s samples "$tree/examples"
reject 'B53 linked examples root' 'examples/ is missing or is a symlink'
fresh
mkdir -p "$tree/.lake"
(
  exec 8<"$tree/.lake"
  flock -n 8
  reject 'B54 simultaneous check' 'another run-boundary.sh is checking'
)
fresh
mkdir "$work/interrupt"
cat > "$work/interrupt/lake" <<'SHIM'
#!/usr/bin/env bash
kill -TERM "$PPID"
SHIM
chmod +x "$work/interrupt/lake"
PATH="$work/interrupt:$PATH" check 143 'B55 interrupted build restores examples' ''
for roots in '[]' '"Extra"'; do
  fresh
  add_lib Extra
  set_defaults '["mitos-run", "Extra"]'
  printf 'roots = %s\n' "$roots" >> "$lakefile"
  reject "B56 invalid library roots $roots" "roots = $roots"
done
fresh
sed -i '1a testDriver = "«mitos-run»"' "$lakefile"
check 0 'B57 control: testDriver names an executable of run/' 'ok   run/'
fresh
sed -i '1a testDriver = "mitos-core/«mitos-run»"' "$lakefile"
reject 'B57 testDriver names a target of another package' 'testDriver = "mitos-core/\u00abmitos-run\u00bb"'
fresh
add_lib Extra
set_defaults '["mitos-run", "Extra"]'
sed -i '1a testDriver = "«Extra»"' "$lakefile"
reject 'B58 testDriver names a library of run/' 'testDriver = "\u00abExtra\u00bb"'
fresh
sed -i '1a testDriver = "«mitos-run»"\ntestDriverArgs = ["--record-dir", "/tmp"]' "$lakefile"
reject 'B59 test driver arguments' 'the key "testDriverArgs"'
fresh
sed -i '1a requiresModuleSystem = true' "$lakefile"
check 0 'B60 control: requiresModuleSystem = true' 'ok   run/'
for value in false 1 '"true"'; do
  fresh
  sed -i "1a requiresModuleSystem = $value" "$lakefile"
  reject "B60 requiresModuleSystem = $value" "requiresModuleSystem = $value, and only true is allowed"
done
for kind in lean_lib lean_exe; do
  fresh
  case $kind in
    lean_lib) add_lib Extra; set_defaults '["mitos-run", "Extra"]' ;;
    lean_exe) printf '\n[[lean_exe]]\nname = "more"\nroot = "More"\n' >> "$lakefile"; set_defaults '["mitos-run", "more"]' ;;
  esac
  echo 'requiresModuleSystem = true' >> "$lakefile"
  reject "B61 requiresModuleSystem inside a $kind" 'the key "requiresModuleSystem" in the'
done
fresh
sed -i '1a allowNonModules = true' "$lakefile"
reject 'B62 allowNonModules' 'the key "allowNonModules"'
fresh
printf 'module\n\npublic def main : IO UInt32 := return 0\n' > "$tree/run/Main.lean"
check 0 'B63 control: a module with a public main' 'ok   run/'
fresh
printf 'module\n\ndef main : IO UInt32 := return 0\n' > "$tree/run/Main.lean"
reject 'B63 a module whose main is private' 'run/.lake/build/ir/Main.c defines no _lean_main'
echo 'run-boundary: done'
