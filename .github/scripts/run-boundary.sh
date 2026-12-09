#!/usr/bin/env bash
set -euo pipefail

[ $# -le 1 ] || { echo "usage: run-boundary.sh [<root>]" >&2; exit 2; }
root=$(cd "${1:-$(dirname "$0")/../..}" && pwd)
cd "$root"
fail() { echo "::error::run-boundary.sh: $*" >&2; exit 1; }

mkdir -p .lake
exec {lock_fd}<.lake
flock -n "$lock_fd" || fail "another run-boundary.sh is checking this project"
left=$(find .lake -maxdepth 1 -name 'run-boundary.*' -print)
[ -z "$left" ] || fail "an earlier run left examples/ moved aside in $(printf '%q' "$left"); move it back, then run again"
for d in examples run; do
  [ -d "$d" ] && [ ! -L "$d" ] || fail "$d/ is missing or is a symlink"
done
[ ! -e run/lakefile.lean ] && [ ! -L run/lakefile.lean ] \
  || fail "run/lakefile.lean runs code when Lake loads it; run/ is configured by run/lakefile.toml only"
for f in run/lakefile.toml run/lake-manifest.json core/lake-manifest.json; do
  [ -f "$f" ] && [ ! -L "$f" ] || fail "$f is missing or is not a regular file"
done
odd=$(find run -path run/.lake -prune -o ! -type f ! -type d -print -quit) || fail "find could not read all of run/"
[ ! -L "$odd" ] || fail "$(printf '%q' "$odd") is a symbolic link; run/ holds no symbolic link, because Lake follows a link out of run/ and skips a directory link that dangles once examples/ is moved aside"
[ -z "$odd" ] || fail "$(printf '%q' "$odd") is not a regular file or a directory; run/ holds only regular files and directories"
if git rev-parse --is-inside-work-tree >/dev/null 2>&1; then
  tracked=$(git ls-files -- run/.lake) || fail "git could not list the tracked files under run/.lake"
  [ -z "$tracked" ] || fail "git tracks $(printf '%q' "${tracked%%$'\n'*}") under run/.lake; run/.lake holds no tracked file, because every build of run/ reads it"
fi
cmp -s run/lean-toolchain lean-toolchain || fail "run/lean-toolchain differs from the root lean-toolchain"
why=$(python3 -I - run/lakefile.toml <<'PY'
import json, re, sys, tomllib

def refuse(why):
    print(why)
    sys.exit(1)

def shown(value):
    return json.dumps(value, default=str)

def outside(what):
    refuse(f"run/lakefile.toml has {what}, outside the schema that run-boundary.sh allows; a key or value outside it is a .github/ change")

def module(value):
    return isinstance(value, str) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*", value) is not None

try:
    with open(sys.argv[1], "rb") as f:
        cfg = tomllib.load(f)
except (tomllib.TOMLDecodeError, UnicodeDecodeError) as err:
    refuse(f"run/lakefile.toml is not TOML that tomllib reads ({err})")
for key in cfg:
    if key not in ("name", "defaultTargets", "testDriver", "packagesDir", "requiresModuleSystem", "leanOptions", "require", "lean_lib", "lean_exe"):
        outside(f"the key {shown(key)}")
for key, value in (("name", "mitos-run"), ("packagesDir", "../core/.lake/packages"), ("require", [{"name": "mitos-core", "path": "../core"}])):
    if cfg.get(key) != value:
        outside(f"{key} = {shown(cfg[key])}" if key in cfg else f"no {key}")
if "requiresModuleSystem" in cfg and cfg["requiresModuleSystem"] is not True:
    outside(f"requiresModuleSystem = {shown(cfg['requiresModuleSystem'])}, and only true is allowed")
options = cfg.get("leanOptions", {})
if not isinstance(options, dict):
    outside(f"leanOptions = {shown(options)}")
for key, value in options.items():
    if key not in ("warningAsError", "autoImplicit", "relaxedAutoImplicit") or not isinstance(value, bool):
        outside(f"the Lean option {shown(key)} = {shown(value)}")
rules = {
    "lean_lib": {"name": module, "roots": lambda v: isinstance(v, list) and v != [] and all(module(r) for r in v)},
    "lean_exe": {"name": lambda v: isinstance(v, str) and re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]*", v) is not None,
                 "root": module, "supportInterpreter": lambda v: isinstance(v, bool)},
}
names = []
for kind, rule in rules.items():
    tables = cfg.get(kind, [])
    if not isinstance(tables, list) or not all(isinstance(t, dict) and isinstance(t.get("name"), str) for t in tables):
        refuse(f"run/lakefile.toml has a {kind} that is not a [[{kind}]] table with a string name")
    for t in tables:
        for key, value in t.items():
            if key not in rule:
                outside(f"the key {shown(key)} in the {kind} {shown(t['name'])}")
            if not rule[key](value):
                outside(f"{key} = {shown(value)} in the {kind} {shown(t['name'])}")
        if kind == "lean_exe" and "root" not in t:
            outside(f"the lean_exe {shown(t['name'])} with no root")
    names += [t["name"] for t in tables]
if "testDriver" in cfg and cfg["testDriver"] not in [f"«{t['name']}»" for t in cfg.get("lean_exe", [])]:
    outside(f"testDriver = {shown(cfg['testDriver'])}, which is not «name» of a lean_exe of run/")
default = cfg.get("defaultTargets")
if not isinstance(default, list) or not default or not all(isinstance(n, str) for n in default):
    refuse("run/lakefile.toml has no defaultTargets, or an empty one, so lake --dir run build builds nothing; name every lean_lib and lean_exe of run/ in defaultTargets")
missing = sorted(set(names) - set(default))
if missing:
    refuse(f"run/lakefile.toml leaves {json.dumps(missing)} out of defaultTargets, so the build with examples/ moved aside does not reach them; name every lean_lib and lean_exe of run/ in defaultTargets")
for n in default:
    if n not in names:
        outside(f"the defaultTargets entry {shown(n)}, which names no lean_lib or lean_exe of run/")
PY
) || fail "${why:-python3 3.11 or later could not check the targets of run/lakefile.toml}"

jq -se 'length == 1' run/lake-manifest.json >/dev/null 2>&1 \
  || fail "run/lake-manifest.json is not one JSON document"
jq -e --slurpfile core core/lake-manifest.json '
  def git: [.packages[] | select(.type == "git") | del(.inherited)] | sort;
  .packagesDir == "../core/.lake/packages"
  and ([.packages[] | select(.type != "git")]
       == [{type: "path", scope: "", name: "«mitos-core»", manifestFile: "lake-manifest.json", inherited: false, dir: "../core", copy: false, configFile: "lakefile.toml"}])
  and git == ($core[0] | git)
' run/lake-manifest.json >/dev/null \
  || fail "run/lake-manifest.json may list only «mitos-core» at ../core, the git packages core/lake-manifest.json pins, and packagesDir ../core/.lake/packages, each entry field for field as Lake writes it"

hold=$(mktemp -d "$root/.lake/run-boundary.XXXXXX")
restore() {
  trap - EXIT
  if [ -d "$hold/examples" ]; then
    if [ -e "$root/examples" ] || [ -L "$root/examples" ]; then
      fail "the build made a new examples/ while the real one was moved aside; the real one stays in $hold"
    fi
    mv -T "$hold/examples" "$root/examples" || fail "could not restore examples/ from $hold"
  fi
  rm -rf "$hold"
}
trap restore EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
rm -rf run/.lake
cp run/lake-manifest.json "$hold/lake-manifest.json"
mv -T examples "$hold/examples"
status=0
lake --dir run build || status=$?
[ "$status" -eq 0 ] || fail "run/ does not build with examples/ moved aside (exit $status)"
cmp -s "$hold/lake-manifest.json" run/lake-manifest.json \
  || fail "the build changed run/lake-manifest.json, so run/lakefile.toml requires more than the manifest lists"
roots=$(python3 -I -c 'import sys, tomllib
with open(sys.argv[1], "rb") as f:
    for exe in tomllib.load(f).get("lean_exe", []):
        print(exe["root"])' run/lakefile.toml) || fail "could not read the executable roots of run/lakefile.toml"
for r in $roots; do
  ir=run/.lake/build/ir/${r//.//}.c
  [ -f "$ir" ] || fail "the build left no $ir for the root $r of a lean_exe of run/"
  grep -Eq '^LEAN_EXPORT lean_object\* _lean_main\(' "$ir" \
    || fail "$ir defines no _lean_main: the root $r of a lean_exe of run/ has no public main, because in a module a main without public is private, and the linker then takes another main from the toolchain's libraries, one that behaves as lean4export and exits 0"
done
restore
echo "ok   run/ requires only core, it builds with examples/ moved aside, and each executable root has a public main"
