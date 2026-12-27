#!/usr/bin/env bash
# Tests of mitos on small repositories that it makes in a temporary folder. Lake is the second tool:
# what the answer says is built has to be what `lake build` writes.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
lake --dir "$here" build --wfail mitos Mitos Cli > /dev/null
bin=$here/.lake/build/bin/mitos
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
n=0
ok() { n=$((n + 1)); echo "ok: $1"; }
fail() { echo "FAIL: $1" >&2; sed 's/^/    /' "$tmp/out" >&2; exit 1; }
# want <exit code> <name> <command...>: the output goes to $tmp/out
want() { local code=$1 name=$2 got=0; shift 2; "$@" > "$tmp/out" 2>&1 || got=$?; [ "$got" = "$code" ] || fail "$name: exit $got, not $code"; }
has() { grep -qF -- "$1" "$tmp/out" || fail "no \"$1\""; }
hasnt() { ! grep -qF -- "$1" "$tmp/out" || fail "there is \"$1\""; }

r=$tmp/repo
mkdir -p "$r"/{a/A,b,c/C,cases/one,.github/workflows,docs}
cd "$r"
git init -q -b main . && git config user.name test && git config user.email test@example.invalid
cp "$here/lean-toolchain" . && cp lean-toolchain a/ && cp lean-toolchain b/ && cp lean-toolchain c/
printf 'name = "a"\ndefaultTargets = ["A"]\n[[lean_lib]]\nname = "A"\n[[lean_lib]]\nname = "Extra"\n' > a/lakefile.toml
printf 'name = "b"\ndefaultTargets = ["b-main"]\ntestDriver = "b-test"\n[[require]]\nname = "a"\npath = "../a"\n[[lean_exe]]\nname = "b-main"\nroot = "Main"\n[[lean_exe]]\nname = "b-test"\nroot = "Test"\n' > b/lakefile.toml
printf 'import Lake\nopen Lake DSL\npackage c\nrequire a from "../a"\n@[default_target] lean_lib C where globs := #[.submodules `C]\n' > c/lakefile.lean
echo 'def a := 1' > a/A/Base.lean; echo 'import A.Base' > a/A.lean; echo 'def lost := 1' > a/A/Lost.lean; echo 'import A.Base' > a/Extra.lean
printf 'import A\ndef main : IO Unit := pure ()\n' > b/Main.lean; printf '/- import Extra -/\nimport A.Base\ndef main : IO Unit := pure ()\n' > b/Test.lean
echo 'import A' > c/C/One.lean; echo 'import A.Base' > cases/one/Case.lean; echo text > docs/x.md
printf 'jobs:\n  t:\n    steps:\n      - run: lake --dir a build --wfail\n      - run: cd b && lake test\n' > .github/workflows/ci.yml
echo '.lake/' > .gitignore
git add -A && git commit -qm one

want 3 "a draft is open" "$bin" checks a/A/Base.lean
has "OPEN"; has "a draft"; has "lake --dir a build"; has "lake --dir b test"; has "lake --dir b build"; has "lake --dir c build"; hasnt "NO PULL REQUEST"
ok "without a table, the checks come from CI and the packages, and the answer is open"

want 0 "setup" "$bin" setup; has "written  mitos.toml"; has "written  .claude/skills/mitos/SKILL.md"
echo mine >> .claude/skills/mitos/SKILL.md
want 0 "setup again" "$bin" setup; has "kept     mitos.toml"; has "it differs"; grep -q mine .claude/skills/mitos/SKILL.md || fail "setup replaced a changed file"
want 0 "setup by force" "$bin" setup --force; has "kept     mitos.toml"; ! grep -q mine .claude/skills/mitos/SKILL.md || fail "--force kept the file"
want 3 "a written draft is open" "$bin" checks a/A/Base.lean
ok "setup writes a draft, keeps what a person changed, and the draft stays open"

sed -i '/^draft/d; s/^skip = .*/skip = ["docs\/", "mitos.toml", ".claude\/"]/' mitos.toml
want 0 "a table that was read is complete" "$bin" checks a/A/Base.lean
has "COMPLETE"; has "look first at b/Main.lean"; has "look first at b/Test.lean"; has "look first at c/C/One.lean"
cp a/lakefile.toml "$tmp/keep"; sed -i '/^defaultTargets/d' a/lakefile.toml
want 0 "a package without default targets" "$bin" checks a/A.lean; hasnt '[to run] lake --dir a build'
cp "$tmp/keep" a/lakefile.toml
ok "a change reaches other packages, a test driver and a lakefile.lean"

want 0 "a file that nothing builds" "$bin" checks a/A/Lost.lean cases/one/Case.lean docs/x.md
has "! a/A/Lost.lean"; has "! cases/one/Case.lean"; has "1 more need no check"; has "0 checks"
want 0 "a comment is no import" "$bin" checks a/Extra.lean; has "! a/Extra.lean"; has "0 checks"
ok "a file that no check builds is named, and a comment is no import"

# Lake as the second tool. No file that it compiled may be called unbuilt, and no other one built.
(cd a && lake build) > /dev/null 2>&1; (cd b && lake build && lake build b-test) > /dev/null 2>&1; (cd c && lake build) > /dev/null 2>&1
want 0 "doctor" "$bin" doctor; grep '^  !' "$tmp/out" | sed 's/^  ! //' | grep -v '^cases/' | sort > "$tmp/said"
for p in a b c; do
  git ls-files "$p/*.lean" | grep -v lakefile | while read -r f; do
    m=${f#"$p"/}; [ -f "$p/.lake/build/lib/lean/${m%.lean}.olean" ] || echo "$f"
  done
done | sort > "$tmp/lake"
diff "$tmp/said" "$tmp/lake" > "$tmp/out" || fail "Lake built other files than the answer says"
[ -s "$tmp/lake" ] || fail "the comparison with Lake has no unbuilt file"
ok "the files that no check builds are those that Lake did not compile"

printf '\n[[check]]\nrun = "./cases.sh"\nwhen = "nightly only"\npr = false\nbuilds = ["cases/**"]\nreads = ["data/*.txt"]\n' >> mitos.toml
mkdir data; echo 1 > data/x.txt
want 0 "a case" "$bin" checks a/A/Base.lean; has "./cases.sh"; has "nightly only"; [ "$(grep -m1 "^\[to run\]" "$tmp/out")" = "[to run] ./cases.sh" ] || fail "the nightly check is not first"; has "look first at cases/one/Case.lean"
want 0 "data" "$bin" checks data/x.txt; has "compiles or reads data/x.txt"; has "1 check"
ok "a check can compile and read files that no lakefile names"

echo '      - run: lake --dir a exe other' >> .github/workflows/ci.yml
want 3 "a new CI command" "$bin" checks a/A.lean; has 'ci.yml:6 runs `lake --dir a exe other`'
git checkout -q .github
echo '      - run: b/.lake/build/bin/scan --all' >> .github/workflows/ci.yml
want 3 "a program that Lake built" "$bin" checks a/A.lean; has 'ci.yml:6 runs `lake --dir b exe scan`'
git checkout -q .github
printf 'import\n' > a/A/Bad.lean
want 3 "a header that Lean cannot read" "$bin" checks a/A.lean; has "a/A/Bad.lean"; rm a/A/Bad.lean
cp b/lakefile.toml "$tmp/keep"; echo '[[' >> b/lakefile.toml
want 3 "a lakefile that Lake cannot read" "$bin" checks a/A.lean; has "could not read b"; cp "$tmp/keep" b/lakefile.toml
ok "what a reader cannot read opens the answer"

printf 'jobs:\n  t:\n    steps:\n      - uses: leanprover/lean-action@v1\n' > .github/workflows/action.yml
want 3 "the action for Lean projects" "$bin" checks a/A.lean; has 'action.yml:4 runs `lake build`'; rm .github/workflows/action.yml

want 0 "nothing passed yet" "$bin" checks a/A/Base.lean; hasnt "[passed]"
want 0 "a run" "$bin" run "lake --dir a build --wfail"; want 7 "a failed run" "$bin" run "exit 7"
sed -i 's/run = "lake --dir a build"/run = "lake --dir a build --wfail"/' mitos.toml
want 0 "the table changed" "$bin" checks a/A/Base.lean; hasnt "[passed]"
want 0 "a run" "$bin" run "lake --dir a build --wfail"; want 0 "a pass" "$bin" checks a/A/Base.lean; has "[passed] lake --dir a build --wfail"
echo 'def b := 2' >> a/A/Base.lean; want 0 "an edit" "$bin" checks a/A/Base.lean; hasnt "[passed]"
[ -z "$(git diff --cached --name-only)" ] || fail "the index changed"
ok "a pass counts only for the same files"

git add -A; git commit -qm two; git switch -qc work; git mv a/A/Base.lean a/A/Core.lean
want 0 "a renamed file" "$bin" checks; has "look first at b/Test.lean"; has "2 changed files"
(cd b && want 0 "a path from a folder" "$bin" checks Main.lean; has "lake --dir b build")
want 1 "a wrong name" "$bin" checks nope.lean; has "not a file of this repository"
want 0 "json" "$bin" checks --json; python3 -c 'import json,sys; d=json.load(open(sys.argv[1])); assert d["complete"] and d["checks"][0]["run"]' "$tmp/out" || fail "json"
ok "changes since main, renamed files, other folders, wrong names and JSON"

# A plain pattern as the second reader of imports, on this repository.
cd "$here/.."
if [ -f core/Mitos/Core.lean ]; then
  git ls-files '*.lean' | grep -v testdata > "$tmp/files"
  xargs lean --deps-json < "$tmp/files" > "$tmp/deps.json"
  python3 - "$tmp/files" "$tmp/deps.json" > "$tmp/out" <<'P' || fail "Lean and the pattern read other imports"
import json, re, sys
files = open(sys.argv[1]).read().split()
bad = 0
for f, r in zip(files, json.load(open(sys.argv[2]))["imports"], strict=True):
    lean = {i["module"] for i in r["result"]["imports"]} - {"Init"}
    text = re.sub(r"/-.*?-/|--[^\n]*", "", open(f).read(), flags=re.S)
    seen = set(re.findall(r"^\s*(?:public )?(?:meta )?import (?:all )?([\w.«»]+)", text, re.M)) - {"Init"}
    # Below the header the pattern can match text of a string, so only a miss of Lean's is an error there.
    if lean - seen: bad += 1; print(f, "only Lean:", lean - seen)
    if seen - lean: print(f, "only the pattern:", seen - lean)
print(len(files), "files"); sys.exit(bad > 0)
P
  ok "a plain pattern finds every import that Lean gives ($(tail -1 "$tmp/out"); it alone sees imports in $(grep -c 'only the pattern' "$tmp/out" || true))"
  cat "$tmp/out" | grep 'only the pattern' | head -5 || true
fi
echo "$n groups passed"
