#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
fail() { printf 'FAIL %s\n' "$*" >&2; exit 1; }
ok() { printf 'ok   %s\n' "$*"; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

mkdir -p "$work/bin"
cat > "$work/bin/lake" <<'STUB'
#!/usr/bin/env bash
set -euo pipefail
echo "$*" >> "$LAKE_LOG"
[ "$1 $2 $3" = "exe mitos-gate accept" ] || exit 9
case " $* " in *" --paranoid "*) ;; *) exit 8 ;; esac
plugin=; model=; record=false
while [ $# -gt 0 ]; do
  case $1 in --plugin) plugin=$2; shift ;; --model) model=$2; shift ;; --record) record=true ;; esac
  shift
done
if [ "$plugin" = "${REJECT:-}" ]; then echo "VERDICT: REJECTED"; exit 1; fi
if $record; then printf '{"plugin": "%s", "model": "%s", "core": "%s"}\n' "$plugin" "$model" "${CORE:-c1}" > "examples/acme/accepted/$plugin.json"; fi
echo "VERDICT: ACCEPTED"
STUB
chmod +x "$work/bin/lake"

record() {
  printf '{"plugin": "%s", "model": "%s", "core": "c1"}\n' "$1" "Models.$1.model" > "$work/repo/examples/acme/accepted/$1.json"
}

fresh() {
  rm -rf "$work/repo"
  mkdir -p "$work/repo/.github/scripts" "$work/repo/examples/acme/Plugins" "$work/repo/examples/acme/accepted"
  cp "$root/.github/scripts/accept-plugins.sh" "$work/repo/.github/scripts/"
  for p in ToyRequire GoMod; do
    : > "$work/repo/examples/acme/Plugins/$p.lean"
    record "$p"
  done
  git -C "$work/repo" init -q
  git -C "$work/repo" add -A
  git -C "$work/repo" -c user.name=t -c user.email=t@t commit -qm base
  : > "$work/lake.log"
}
run() {
  status=0
  (cd "$work/repo" && PATH="$work/bin:$PATH" LAKE_LOG="$work/lake.log" "$@" \
    .github/scripts/accept-plugins.sh "${args[@]}") > "$work/out" 2>&1 || status=$?
}
expect() {
  [ "$status" = "$1" ] || { cat "$work/out" >&2; fail "$2: exit $status, wanted $1"; }
  [ -z "${3:-}" ] || grep -qF -- "$3" "$work/out" || { cat "$work/out" >&2; fail "$2: no '$3'"; }
  ok "$2"
}

no_accept() { [ ! -s "$work/lake.log" ] || fail "$1: an accept ran"; }

args=(--record)
fresh; run env; expect 0 "A1 both plugins accepted with --paranoid --record, records unchanged"
[ "$(grep -c -- '--paranoid --record$' "$work/lake.log")" = 2 ] || fail "A1: not two --paranoid --record calls"
fresh; run env CORE=c2; expect 1 "A2 a record that differs from the gate's is red" "is not what accept --record writes"
git -C "$work/repo" add -- examples/acme/accepted/
run env CORE=c2
expect 1 "A2-staged a staged record that matches the gate's is red" "the gate left files that are not committed: M  examples/acme/accepted/GoMod.json"
fresh; record Notes; : > "$work/repo/examples/acme/Plugins/Notes.lean"
run env
expect 1 "A2-untracked an untracked record that matches the gate's is red" "the gate left files that are not committed: ?? examples/acme/accepted/Notes.json"
fresh; git -C "$work/repo" rm -q examples/acme/accepted/GoMod.json; run env; expect 1 "A3 a deleted record is red" "accepted/ holds records for [ToyRequire ]"
fresh; : > "$work/repo/examples/acme/Plugins/Evil.lean"; run env; expect 1 "A4 an extra plugin is red before any accept" "Plugins/ holds [Evil GoMod ToyRequire ]"
no_accept A4
fresh; echo '{}' > "$work/repo/examples/acme/accepted/Evil.json"; run env; expect 1 "A5 an orphan record is red" "accepted/ holds records for"
fresh; : > "$work/repo/examples/acme/accepted/.GoMod.json.1.tmp"; run env; expect 1 "A6 a temp file in accepted/ is red" "not a record"
fresh; run env REJECT=GoMod; expect 1 "A7 a rejected plugin is red" "VERDICT: REJECTED"
args=(--no-record)
fresh; run env CORE=c2; expect 0 "A8 --no-record passes no --record and checks no record"
grep -q -- '--record' "$work/lake.log" && fail "A8: --record was passed"
[ "$(wc -l < "$work/lake.log")" -eq 2 ] || fail "A8: wanted two accepts"
args=(--bogus)
fresh; run env; expect 2 "A9 an unknown mode is a usage error" "usage:"

if grep -qE '^[[:space:]]*(declare[[:space:]]+-a[[:space:]]+)?PLUGINS=' "$root/.github/scripts/accept-plugins.sh"; then
  fail "A10 a hardcoded PLUGINS array holds the record list"
fi
direct=$(grep -n 'mitos-gate accept' "$root"/.github/workflows/*.yml "$root/.github/scripts/ci-lane.sh" || true)
[ -z "$direct" ] || fail "A10 a workflow or CI lane runs mitos-gate accept itself: $direct"
grep -qFx '  step "Every record is accepted, and the gate writes the committed record" .github/scripts/accept-plugins.sh --record' \
  "$root/.github/scripts/ci-lane.sh" || fail "A10 the CI accept lane does not accept every record through accept-plugins.sh"
grep -qF 'accept-plugins.sh --record' "$root/.github/workflows/nightly.yml" || fail "A10 nightly does not run accept-plugins.sh --record"
grep -q 'accept-plugins.sh --no-record' "$root/.github/workflows/nightly.yml" || fail "A10 the canary does not run accept-plugins.sh --no-record"
ok "A10 every workflow accepts through accept-plugins.sh"
args=(--record)
fresh; ln -s GoMod.lean "$work/repo/examples/acme/Plugins/Evil.lean"; run env
expect 1 "A11 an extra symlink plugin is red before any accept" "nonregular Lean entry"
no_accept A11
fresh; mkdir "$work/repo/examples/acme/Plugins/Evil"; : > "$work/repo/examples/acme/Plugins/Evil/X.lean"; run env
expect 1 "A12 a plugin in a subdirectory of Plugins/ is red before any accept" "examples/acme/Plugins/Evil/X.lean"
no_accept A12
fresh; mkdir -p "$work/repo/examples/acme/Models"; : > "$work/repo/examples/acme/Models/X.lean"
ln -s ../Models "$work/repo/examples/acme/Plugins/Evil"; run env
expect 1 "A13 a symlink to a directory in Plugins/ is red before any accept" "examples/acme/Plugins/Evil"
no_accept A13
args=(--lint-only)
fresh; run env; expect 0 "A14-lint --lint-only runs gate 0 and gate 1 for each plugin and does not record"
[ "$(grep -c -- '--lint-only$' "$work/lake.log")" = 2 ] || fail "A14-lint: not two --lint-only calls"
grep -q -- '--record' "$work/lake.log" && fail "A14-lint: --record was passed"
grep -q ' build' "$work/lake.log" && fail "A14-lint: a build ran"
fresh; run env REJECT=GoMod; expect 1 "A15-lint a lint rejection stops the step" "VERDICT: REJECTED"
[ "$(wc -l < "$work/lake.log")" = 1 ] || fail "A15-lint: the rejection did not stop at the first plugin"
python3 - "$root/.github/scripts/ci-lane.sh" "$root/.github/workflows/ci.yml" "$root/.github/workflows/nightly.yml" <<'PY' || fail "A16-lint a judged build is not gated on the lint step"
import re, sys
build = re.compile(
    r"cd examples/acme && lake build|lake --dir eval/(?:score|diff) (?:build|exe)"
)

lanes_path = sys.argv.pop(1)
src = open(lanes_path).read()
if not re.search(r"(?m)^set -euo pipefail$", src):
    sys.exit(f"{lanes_path}: no set -euo pipefail, so a failed lint does not stop the lane")
funcs = {}
for m in re.finditer(r"(?ms)^([a-z_]+)\(\) \{\n(.*?)^\}$", src):
    funcs[m.group(1)] = m.group(2)
for m in re.finditer(r"(?m)^([a-z_]+)\(\) \{ (.*) \}$", src):
    funcs[m.group(1)] = m.group(2)
lane = funcs.get("eval_lane")
if lane is None or not build.search(lane):
    sys.exit(f"{lanes_path}: eval_lane does not build the example workspace")
first = [l for l in lane.splitlines() if l.strip() and not l.lstrip().startswith("#")][0]
if not re.fullmatch(r'  step "[^"]*" \.github/scripts/accept-plugins\.sh --lint-only', first):
    sys.exit(f"{lanes_path}: the first step of eval_lane is not the bare lint: {first}")
for name, body in funcs.items():
    if name == "eval_lane" or not build.search(body):
        continue
    call = re.compile(rf"(?m)(?:^\s+|[\"';|&(] *){name}(?:\s|;|$)")
    if len(call.findall(src)) != len(call.findall(lane)):
        sys.exit(f"{lanes_path}: {name} runs a judged build and is called outside eval_lane")
outside = re.sub(r"(?ms)^[a-z_]+\(\) \{\n.*?^\}$", "", src)
if build.search(outside):
    sys.exit(f"{lanes_path}: a judged build runs outside a function")

def steps_of(path):
    lines = open(path).read().splitlines()
    in_jobs = False
    job = None
    step = None
    found = []
    def flush():
        nonlocal step
        if step is not None:
            found.append((job, "\n".join(step)))
            step = None
    for line in lines:
        if line == "jobs:":
            in_jobs = True
            continue
        if not in_jobs:
            continue
        if line.startswith("  ") and not line.startswith("   ") and line.endswith(":"):
            flush()
            job = line.strip()[:-1]
            continue
        if line.startswith("      - "):
            flush()
            step = [line]
            continue
        if step is not None and (line.startswith("       ") or line.strip() == ""):
            step.append(line)
        elif step is not None:
            flush()
    flush()
    return found

for path in sys.argv[1:]:
    current = None
    lint_id = None
    gated = set()
    for job_name, text in steps_of(path):
        if current != job_name:
            current = job_name
            lint_id = None
        if "accept-plugins.sh --lint-only" in text:
            if re.search(r"(?m)^\s*continue-on-error:", text):
                sys.exit(f"{path} {job_name}: the lint step sets continue-on-error")
            found = re.search(r"(?m)^\s*id:\s*(\S+)", text)
            if not found:
                sys.exit(f"{path} {job_name}: the lint step has no id")
            lint_id = found.group(1)
        if build.search(text):
            if not lint_id:
                sys.exit(f"{path} {job_name}: a judged build has no lint step before it")
            if f"steps.{lint_id}.outcome == 'success'" not in text:
                sys.exit(f"{path} {job_name}: a judged build does not require {lint_id} to succeed")
            gated.add(job_name)
    needed = {"ci.yml": set(), "nightly.yml": {"full", "diff"}}
    name = path.rsplit("/", 1)[-1]
    missing = needed[name] - gated
    if missing:
        sys.exit(f"{path}: no gated judged build in {', '.join(sorted(missing))}")
PY
ok "A16-lint judged builds require the lint step to succeed"

args=(--list)
fresh; run env; expect 0 "A14 --list prints the matrix and runs no accept"
[ "$(cat "$work/out")" = '["GoMod","ToyRequire"]' ] || fail "A14: wrong matrix"
no_accept A14

fresh; : > "$work/repo/examples/acme/Plugins/Docs_2.lean"; record Docs_2
git -C "$work/repo" add examples/acme
git -C "$work/repo" -c user.name=t -c user.email=t@t commit -qm 'add Docs_2'
args=(--list); run env
expect 0 "A15 a third committed record expands the matrix"
[ "$(cat "$work/out")" = '["Docs_2","GoMod","ToyRequire"]' ] || fail "A15: wrong matrix"
no_accept A15
for mode in --lint-only --record; do
  : > "$work/lake.log"
  args=("$mode"); run env; expect 0 "A15 a new committed record adds one gate call ($mode)"
  [ "$(wc -l < "$work/lake.log")" -eq 3 ] || fail "A15: wanted three gate calls"
  for plugin in Docs_2 GoMod ToyRequire; do
    grep -qxF "exe mitos-gate accept --workspace examples/acme --plugin $plugin --model Models.$plugin.model --paranoid $mode" "$work/lake.log" || fail "A15: missing $plugin ($mode)"
  done
done

for mode in --record --no-record; do
  args=("$mode" ToyRequire)
  fresh; run env; expect 0 "A16 a named plugin runs alone ($mode)"
  call='exe mitos-gate accept --workspace examples/acme --plugin ToyRequire --model Models.ToyRequire.model --paranoid'
  if [ "$mode" = --record ]; then call+=' --record'; fi
  [ "$(cat "$work/lake.log")" = "$call" ] || fail "A16: wrong accept call"
done
args=(--record Unknown)
fresh; run env; expect 1 "A17 an unknown plugin is refused" "no record for Unknown"
no_accept A17

for mode in --list --lint-only --record --no-record; do
  args=("$mode")
  fresh; rm "$work/repo/examples/acme/Plugins/"*.lean "$work/repo/examples/acme/accepted/"*.json
  run env; expect 1 "A18 no records is red ($mode)" "accepted/ holds no record"
  no_accept A18
done

args=(--record GoMod)
fresh; sed -i s/Models.ToyRequire.model/Models.GoMod.model/ "$work/repo/examples/acme/accepted/ToyRequire.json"
run env; expect 1 "A19 an unselected record with the wrong model is red before any accept" "does not name the model Models.ToyRequire.model"
no_accept A19
args=(--no-record)
fresh; echo '{' > "$work/repo/examples/acme/accepted/GoMod.json"; run env
expect 1 "A20 malformed JSON is red before any accept" "does not name the plugin GoMod"
no_accept A20
args=(--list)
fresh; sed -i 's/"plugin": "GoMod"/"plugin": "Other"/' "$work/repo/examples/acme/accepted/GoMod.json"
run env; expect 1 "A21 a record naming a different plugin is red" "does not name the plugin GoMod"
no_accept A21

for mode in --list --lint-only --record --no-record; do
  args=("$mode" GoMod)
  case $mode in --record|--no-record) args+=(ToyRequire) ;; esac
  fresh; run env; expect 2 "A22 extra arguments are a usage error ($mode)" "usage:"
  no_accept A22
done

args=(--list)
fresh; rm "$work/repo/examples/acme/Plugins/"*.lean "$work/repo/examples/acme/accepted/"*.json
for p in Zed alpha; do : > "$work/repo/examples/acme/Plugins/$p.lean"; record "$p"; done
loc=$(locale -a 2>/dev/null | grep -ixE 'en_US\.utf-?8' | head -n 1 || true)
if [ -n "$loc" ]; then run env LC_ALL="$loc"; else run env; fi
expect 0 "A23 --list sorts in the C locale${loc:+, also under LC_ALL=$loc}"
[ "$(cat "$work/out")" = '["Zed","alpha"]' ] || fail "A23: --list printed $(cat "$work/out")"

args=(--record)
fresh; mv "$work/repo/examples/acme/accepted/GoMod.json" "$work/repo/GoMod.json"
ln -s ../../../GoMod.json "$work/repo/examples/acme/accepted/GoMod.json"; run env
expect 1 "A24 a record that links to a regular file outside accepted/ is red before any accept" "not a record"
no_accept A24
for mode in --record --no-record --list; do
  args=("$mode")
  fresh; printf '%s\n' '{"plugin":"GoMod","model":"Models.ToyRequire.model"}' '{"plugin":"GoMod","model":"Models.GoMod.model"}' > "$work/repo/examples/acme/accepted/GoMod.json"
  run env; expect 1 "A25 a record of two JSON documents is red before any accept ($mode)" "is not one JSON document"
  no_accept A25
done
for mode in --record --no-record; do
  args=("$mode" "")
  fresh; run env; expect 2 "A26 an empty plugin name is a usage error ($mode)" "usage:"
  no_accept A26
done
args=(--list)
fresh; rm -r "$work/repo/examples/acme/accepted" "$work/repo/examples/acme/Plugins"; run env
expect 1 "A27 no record directories in a checkout is red" "accepted/ holds no record"
no_accept A27
fresh; mv "$work/repo/examples/acme/accepted" "$work/repo/records"
ln -s ../../records "$work/repo/examples/acme/accepted"; run env
expect 1 "A28 the record directory itself must reside in the workspace" "not a symbolic link"
no_accept A28
fresh; : > "$work/repo/examples/acme/Plugins/README"; run env
expect 1 "A29 Plugins/ holds only valid plugin files" "invalid plugin name"
no_accept A29
args=(--record)
for name in 2Docs _Docs Docs-2; do
  fresh; record "$name"; run env
  expect 1 "A30 invalid record filename $name.json" "not a record: examples/acme/accepted/$name.json"
  no_accept A30
  fresh; : > "$work/repo/examples/acme/Plugins/$name.lean"; run env
  expect 1 "A31 invalid plugin filename $name.lean" "invalid plugin name: examples/acme/Plugins/$name.lean"
  no_accept A31
done
for field in plugin model; do
  for kind in missing array; do
    fresh
    fixture=$work/repo/examples/acme/accepted/GoMod.json
    jq --arg field "$field" --arg kind "$kind" 'if $kind == "missing" then del(.[$field]) else .[$field] |= [.] end' "$fixture" > "$work/record.json"
    mv "$work/record.json" "$fixture"
    run env
    expect 1 "A32 invalid $field field ($kind)" "does not name the $field "
    no_accept A32
  done
done
echo "accept-plugins: done"
