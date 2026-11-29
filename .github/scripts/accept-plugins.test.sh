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
plugin=; record=false
while [ $# -gt 0 ]; do
  case $1 in --plugin) plugin=$2; shift ;; --record) record=true ;; esac
  shift
done
if [ "$plugin" = "${REJECT:-}" ]; then echo "VERDICT: REJECTED"; exit 1; fi
if $record; then printf '{"plugin": "%s", "core": "%s"}\n' "$plugin" "${CORE:-c1}" > "examples/acme/accepted/$plugin.json"; fi
echo "VERDICT: ACCEPTED"
STUB
chmod +x "$work/bin/lake"

fresh() {
  rm -rf "$work/repo"
  mkdir -p "$work/repo/.github/scripts" "$work/repo/examples/acme/Plugins" "$work/repo/examples/acme/accepted"
  cp "$root/.github/scripts/accept-plugins.sh" "$work/repo/.github/scripts/"
  for p in ToyRequire GoMod; do
    : > "$work/repo/examples/acme/Plugins/$p.lean"
    printf '{"plugin": "%s", "core": "c1"}\n' "$p" > "$work/repo/examples/acme/accepted/$p.json"
  done
  git -C "$work/repo" init -q
  git -C "$work/repo" add -A
  git -C "$work/repo" -c user.name=t -c user.email=t@t commit -qm base
  : > "$work/lake.log"
}
run() {
  status=0
  (cd "$work/repo" && PATH="$work/bin:$PATH" LAKE_LOG="$work/lake.log" "$@" \
    .github/scripts/accept-plugins.sh "$mode") > "$work/out" 2>&1 || status=$?
}
expect() {
  [ "$status" = "$1" ] || { cat "$work/out" >&2; fail "$2: exit $status, wanted $1"; }
  [ -z "${3:-}" ] || grep -qF -- "$3" "$work/out" || { cat "$work/out" >&2; fail "$2: no '$3'"; }
  ok "$2"
}

mode=--record
fresh; run env; expect 0 "A1 both plugins accepted with --paranoid --record, records unchanged"
[ "$(grep -c -- '--paranoid --record$' "$work/lake.log")" = 2 ] || fail "A1: not two --paranoid --record calls"
fresh; run env CORE=c2; expect 1 "A2 a record that differs from the gate's is red" "is not what accept --record writes"
git -C "$work/repo" add -- examples/acme/accepted/
run env CORE=c2
expect 1 "A2-staged a staged record that matches the gate's is red" "the gate left files that are not committed: M  examples/acme/accepted/GoMod.json"
fresh; git -C "$work/repo" rm -q examples/acme/accepted/GoMod.json; run env; expect 1 "A3 a deleted record is red" "accepted/ holds records for [ToyRequire ]"
fresh; : > "$work/repo/examples/acme/Plugins/Evil.lean"; run env; expect 1 "A4 an extra plugin is red before any accept" "Plugins/ holds [Evil GoMod ToyRequire ]"
[ ! -s "$work/lake.log" ] || fail "A4: an accept ran"
fresh; echo '{}' > "$work/repo/examples/acme/accepted/Evil.json"; run env; expect 1 "A5 an orphan record is red" "accepted/ holds records for"
fresh; : > "$work/repo/examples/acme/accepted/.GoMod.json.1.tmp"; run env; expect 1 "A6 a temp file in accepted/ is red" "not a record"
fresh; run env REJECT=GoMod; expect 1 "A7 a rejected plugin is red" "VERDICT: REJECTED"
mode=--no-record
fresh; run env CORE=c2; expect 0 "A8 --no-record passes no --record and checks no record"
grep -q -- '--record' "$work/lake.log" && fail "A8: --record was passed"
mode=--bogus
fresh; run env; expect 2 "A9 an unknown mode is a usage error" "usage:"

direct=$(grep -n 'mitos-gate accept' "$root"/.github/workflows/*.yml || true)
[ -z "$direct" ] || fail "A10 a workflow runs mitos-gate accept itself: $direct"
for f in ci.yml nightly.yml; do
  grep -q 'accept-plugins.sh --record' "$root/.github/workflows/$f" || fail "A10 $f does not run accept-plugins.sh --record"
done
grep -q 'accept-plugins.sh --no-record' "$root/.github/workflows/nightly.yml" || fail "A10 the canary does not run accept-plugins.sh --no-record"
ok "A10 every workflow accepts through accept-plugins.sh"
mode=--record
fresh; ln -s GoMod.lean "$work/repo/examples/acme/Plugins/Evil.lean"; run env
expect 1 "A11 an extra symlink plugin is red before any accept" "nonregular Lean entry"
[ ! -s "$work/lake.log" ] || fail "A11: an accept ran"
fresh; mkdir "$work/repo/examples/acme/Plugins/Evil"; : > "$work/repo/examples/acme/Plugins/Evil/X.lean"; run env
expect 1 "A12 a plugin in a subdirectory of Plugins/ is red before any accept" "examples/acme/Plugins/Evil/X.lean"
[ ! -s "$work/lake.log" ] || fail "A12: an accept ran"
fresh; mkdir -p "$work/repo/examples/acme/Models"; : > "$work/repo/examples/acme/Models/X.lean"
ln -s ../Models "$work/repo/examples/acme/Plugins/Evil"; run env
expect 1 "A13 a symlink to a directory in Plugins/ is red before any accept" "examples/acme/Plugins/Evil"
[ ! -s "$work/lake.log" ] || fail "A13: an accept ran"
mode=--lint-only
fresh; run env; expect 0 "A14 --lint-only runs gate 0 and gate 1 for each plugin and does not record"
[ "$(grep -c -- '--lint-only$' "$work/lake.log")" = 2 ] || fail "A14: not two --lint-only calls"
grep -q -- '--record' "$work/lake.log" && fail "A14: --record was passed"
grep -q ' build' "$work/lake.log" && fail "A14: a build ran"
fresh; run env REJECT=ToyRequire; expect 1 "A15 a lint rejection stops the step" "VERDICT: REJECTED"
[ "$(wc -l < "$work/lake.log")" = 1 ] || fail "A15: the rejection did not stop at the first plugin"
python3 - "$root/.github/workflows/ci.yml" "$root/.github/workflows/nightly.yml" <<'PY' || fail "A16 a judged build is not gated on the lint step"
import re, sys
build = re.compile(
    r"cd examples/acme && lake build|lake --dir eval/(?:score|diff) (?:build|exe)"
)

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
    needed = {"ci.yml": {"checks-eval"}, "nightly.yml": {"full", "diff"}}
    name = path.rsplit("/", 1)[-1]
    missing = needed[name] - gated
    if missing:
        sys.exit(f"{path}: no gated judged build in {', '.join(sorted(missing))}")
PY
ok "A16 judged builds require the lint step to succeed"
echo "accept-plugins: done"
