#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

fail() { printf 'FAIL %s\n' "$*" >&2; exit 1; }

[ -x "$root/.lake/build/bin/mitos-gate" ] || fail "no mitos-gate at .lake/build/bin: run lake build first"
export MITOS_GATE_DIR="$root/gate"

git -C "$root" ls-files '*lean-toolchain' '*lake-manifest.json' >"$work/expected"
[ -s "$work/expected" ] || fail "git ls-files listed no lean-toolchain or lake-manifest.json"

(
  cd "$root"
  find . -name lean-toolchain \
    -not -path '*/.lake/*' \
    -print | sed 's|^\./||' | sort >"$work/found-toolchains"
)
grep -E '(^|/)lean-toolchain$' "$work/expected" | sort >"$work/listed-toolchains"
if ! cmp -s "$work/found-toolchains" "$work/listed-toolchains"; then
  diff -u "$work/found-toolchains" "$work/listed-toolchains" >&2 || true
  fail "toolchain list differs from toolchain_files_to_install"
fi

sort -u "$work/listed-toolchains" >"$work/expected-elan-files"
printf '%s\n' '.github/scripts/install-elan.sh' >>"$work/expected-elan-files"
LC_ALL=C sort -o "$work/expected-elan-files" "$work/expected-elan-files"

cat >"$work/expected-elan-paths" <<'EOF'
~/.elan
EOF

cat >"$work/expected-lake-paths" <<'EOF'
.lake
core/.lake
examples/acme/.lake
eval/score/.lake
eval/mutants/.lake
EOF

save_if="inputs.cache == 'true' && inputs.save == 'true' && (github.event_name == 'push' || github.event_name == 'workflow_dispatch') && github.ref == 'refs/heads/main'"
restore_if="inputs.cache == 'true' && (inputs.save != 'true' || (github.event_name != 'push' && github.event_name != 'workflow_dispatch') || github.ref != 'refs/heads/main')"

read_blocks() {
  awk -v file="$2" '
    function strip(s,    q) {
      gsub(/^[[:space:]]+|[[:space:]]+$/, "", s)
      q = "\047"
      if (substr(s, 1, 1) == q) s = substr(s, 2)
      if (substr(s, length(s), 1) == q) s = substr(s, 1, length(s) - 1)
      return s
    }
    function hash_of(line,    s, n, i, part, out) {
      sub(/[[:space:]]#.*$/, "", line)
      if (!match(line, /hashFiles\([^)]*\)/)) return ""
      s = substr(line, RSTART + 10, RLENGTH - 11)
      out = ""
      n = split(s, part, /,/)
      for (i = 1; i <= n; i++) out = out strip(part[i]) "\n"
      return out
    }
    function emit(    kind, label) {
      if (prefix == "") return
      kind = (uses ~ /cache\/restore/) ? "restore" : "save"
      if (job == "") job = "setup"
      label = file " " job " " kind " " prefix
      printf "BLOCK\t%s\n", label
      printf "PATHS\n%s", paths
      printf "KEY\n%s", key_files
      printf "RESTORE\n%s", restore_files
      if (restore_seen) printf "RESTORE_SEEN\n"
      if (if_text != "") printf "IF\n%s\n", if_text
      else printf "IF\n"
      printf "END\n"
    }
    function reset() {
      in_step = 1
      uses = ""
      paths = ""
      key_files = ""
      restore_files = ""
      restore_seen = 0
      prefix = ""
      if_text = ""
      in_paths = 0
      path_indent = 0
    }
    /^jobs:[[:space:]]*$/ { in_jobs = 1 }
    in_jobs && /^  [A-Za-z0-9-]+:[[:space:]]*$/ {
      if (in_step) emit()
      in_step = 0
      job = $1
      sub(/:$/, "", job)
    }
    /^[[:space:]]*-[[:space:]]/ {
      if (in_step) emit()
      reset()
    }
    in_step && /uses:[[:space:]]*actions\/cache/ { uses = $0 }
    in_step && /^[[:space:]]*if:[[:space:]]*/ {
      if_text = $0
      sub(/^[[:space:]]*if:[[:space:]]*/, "", if_text)
      sub(/[[:space:]]#.*$/, "", if_text)
      gsub(/^[[:space:]]+|[[:space:]]+$/, "", if_text)
    }
    in_step && /^[[:space:]]*path:[[:space:]]*\|[[:space:]]*$/ {
      in_paths = 1
      match($0, /[^[:space:]]/)
      path_indent = RSTART
      next
    }
    in_step && /^[[:space:]]*path:[[:space:]]*[^|[:space:]]/ {
      paths = $0
      sub(/^[[:space:]]*path:[[:space:]]*/, "", paths)
      paths = strip(paths) "\n"
    }
    in_step && in_paths {
      match($0, /[^[:space:]]/)
      if (RSTART <= path_indent) {
        in_paths = 0
      } else {
        paths = paths strip($0) "\n"
        next
      }
    }
    in_step && /key:[[:space:]]*(elan|lake|lean)-/ {
      if ($0 ~ /key:[[:space:]]*elan-/) prefix = "elan"
      else if ($0 ~ /key:[[:space:]]*lake-/) prefix = "lake"
      else prefix = "lean"
      key_files = hash_of($0)
    }
    in_step && /^[[:space:]]*restore-keys:/ { restore_seen = 1 }
    in_step && /restore-keys:[[:space:]]*(elan|lake|lean)-/ {
      restore_files = hash_of($0)
    }
    END { if (in_step) emit() }
  ' "$1"
}

check_block() {
  local label=$1 paths=$2 key=$3 restore=$4 if_text=$5 restore_seen=$6
  local file kind prefix
  file=${label%% *}
  prefix=${label##* }
  kind=${label#* }
  kind=${kind#* }
  kind=${kind%% *}
  case $prefix in
    elan)
      if ! cmp -s "$work/expected-elan-files" "$key"; then
        diff -u "$work/expected-elan-files" "$key" >&2 || true
        fail "$label key: hash list differs from the toolchain files and install-elan.sh"
      fi
      if ! cmp -s "$work/expected-elan-paths" "$paths"; then
        diff -u "$work/expected-elan-paths" "$paths" >&2 || true
        fail "$label path list differs"
      fi
      [ "$restore_seen" = 0 ] || fail "$label elan cache has restore-keys"
      [ ! -s "$restore" ] || fail "$label elan cache has restore-keys"
      ;;
    lake)
      if ! cmp -s "$work/expected" "$key"; then
        diff -u "$work/expected" "$key" >&2 || true
        fail "$label key: hash list differs from git ls-files"
      fi
      if ! cmp -s "$work/expected" "$restore"; then
        diff -u "$work/expected" "$restore" >&2 || true
        fail "$label restore-keys: hash list differs from git ls-files"
      fi
      if ! cmp -s "$work/expected-lake-paths" "$paths"; then
        diff -u "$work/expected-lake-paths" "$paths" >&2 || true
        fail "$label path list differs"
      fi
      ;;
    *)
      fail "$label uses the retired lean- prefix"
      ;;
  esac
  case $kind in
    save)
      [ "$file" = .github/actions/setup/action.yml ] || fail "$label saves outside the setup action"
      [ "$if_text" = "$save_if" ] || fail "$label save condition is not a push or a manual run on main: $if_text"
      ;;
    restore)
      [ "$file" = .github/actions/setup/action.yml ] || fail "$label restores outside the setup action"
      [ "$if_text" = "$restore_if" ] || fail "$label restore condition is not the complement of a push or a manual run on main: $if_text"
      ;;
    *)
      fail "$label has an unknown cache kind"
      ;;
  esac
}

: >"$work/blocks"
while IFS= read -r workflow; do
  rel=${workflow#"$root"/}
  read_blocks "$workflow" "$rel" >>"$work/blocks"
done < <(find "$root/.github" -type f \( -name '*.yml' -o -name '*.yaml' \) | sort)

block_n=0
elan_save=0
elan_restore=0
lake_save=0
lake_restore=0
label=""
section=""
if_text=""
restore_seen=0
: >"$work/names"
while IFS= read -r line || [ -n "$line" ]; do
  case $line in
    BLOCK$'\t'*)
      label=${line#BLOCK$'\t'}
      printf '%s\n' "$label" >>"$work/names"
      block_n=$((block_n + 1))
      section=""
      if_text=""
      restore_seen=0
      : >"$work/paths"
      : >"$work/key"
      : >"$work/restore"
      ;;
    PATHS|KEY|RESTORE|IF)
      section=$line
      ;;
    RESTORE_SEEN)
      restore_seen=1
      ;;
    END)
      [ -n "$label" ] || fail "cache block ended before it started"
      check_block "$label" "$work/paths" "$work/key" "$work/restore" "$if_text" "$restore_seen"
      case $label in
        .github/actions/setup/action.yml\ *\ save\ elan) elan_save=$((elan_save + 1)) ;;
        .github/actions/setup/action.yml\ *\ restore\ elan) elan_restore=$((elan_restore + 1)) ;;
        .github/actions/setup/action.yml\ *\ save\ lake) lake_save=$((lake_save + 1)) ;;
        .github/actions/setup/action.yml\ *\ restore\ lake) lake_restore=$((lake_restore + 1)) ;;
        *) fail "unexpected lean cache block $label" ;;
      esac
      label=""
      section=""
      if_text=""
      ;;
    *)
      case $section in
        PATHS) printf '%s\n' "$line" >>"$work/paths" ;;
        KEY) printf '%s\n' "$line" >>"$work/key" ;;
        RESTORE) printf '%s\n' "$line" >>"$work/restore" ;;
        IF) if_text=$line ;;
        *) fail "unexpected cache-block line: $line" ;;
      esac
      ;;
  esac
done <"$work/blocks"

[ "$elan_save" -eq 1 ] && [ "$elan_restore" -eq 1 ] && [ "$lake_save" -eq 1 ] && [ "$lake_restore" -eq 1 ] \
  || fail "setup action cache blocks are $elan_save/$elan_restore/$lake_save/$lake_restore, want 1/1/1/1"
[ "$block_n" -eq 4 ] || fail "found $block_n lean cache blocks, want 4: $(paste -sd ' ' "$work/names")"

awk '
  function finish(    uses, rest) {
    if (chunk !~ /uses:[[:space:]]*\.\/\.github\/actions\/setup/) return
    uses = index(chunk, "uses: ./.github/actions/setup")
    rest = substr(chunk, uses)
    sub(/\n      - .*/, "", rest)
    if (rest ~ /\n[[:space:]]*save: "false"/) false_n++
    else if (rest ~ /\n[[:space:]]*save:/) bad = bad " " job
    else {
      bare++
      bare_job = bare_job " " job
    }
  }
  /^  [a-z0-9-]+:[[:space:]]*$/ {
    if (job != "") finish()
    job = $1
    sub(/:$/, "", job)
    chunk = ""
    next
  }
  job { chunk = chunk $0 "\n" }
  END {
    if (job != "") finish()
    printf "bare %s%s false %s bad%s\n", bare, bare_job, false_n, bad
    if (bare != 1 || bare_job != " checks" || false_n < 1 || bad != "") exit 1
  }
' "$root/.github/workflows/ci.yml" >"$work/ci-saves" || fail "ci.yml lets a job other than checks save: $(cat "$work/ci-saves" 2>/dev/null)"

cat >"$work/other-saves.py" <<'PY'
import os
import pathlib
import sys
sys.dont_write_bytecode = True
sys.path.append(os.environ["MITOS_GATE_DIR"])
import workflow_tree

bad = []
for path in sorted(pathlib.Path(sys.argv[1]).iterdir()):
    if path.suffix not in (".yml", ".yaml") or path.name == "ci.yml":
        continue
    doc = workflow_tree.load(path)
    jobs = doc.get("jobs")
    for job, body in (jobs or {}).items():
        steps = body.get("steps") if isinstance(body, dict) else None
        for step in steps or []:
            uses = step.get("uses") if isinstance(step, dict) else None
            if not isinstance(uses, str) or ".github/actions/setup" not in uses.lower():
                continue
            given = step.get("with")
            given = {str(k).lower(): v for k, v in given.items()} if isinstance(given, dict) else {}
            if given.get("save") != "false" and given.get("cache") != "false":
                bad.append(f"{path.name}:{job}")
if bad:
    sys.exit("saves: " + " ".join(bad))
PY
other_saves() { python3 -I "$work/other-saves.py" "$1" 2>&1; }
other_saves "$root/.github/workflows" >/dev/null \
  || fail "a workflow other than ci.yml lets the setup action save: $(other_saves "$root/.github/workflows")"
for job in full canary; do
  mkdir -p "$work/nightly-$job"
  cp "$root/.github/workflows/"*.yml "$work/nightly-$job/"
  python3 -I - "$work/nightly-$job/nightly.yml" "$job" <<'PY'
import pathlib
import sys
path = pathlib.Path(sys.argv[1])
text = path.read_text()
start = text.index("\n  " + sys.argv[2] + ":\n")
old = '      - uses: ./.github/actions/setup\n        with:\n          save: "false"\n'
at = text.index(old, start)
path.write_text(text[:at] + "      - uses: ./.github/actions/setup\n" + text[at + len(old):])
PY
  if out=$(other_saves "$work/nightly-$job"); then
    fail "nightly $job with save at its default was accepted"
  fi
  [ "$out" = "saves: nightly.yml:$job" ] || fail "nightly $job failed for another reason: $out"
done
for spelling in 'save: "true"' 'Save: "true"' 'cache: "true"'; do
  rm -rf "$work/record-save"
  mkdir -p "$work/record-save"
  cp "$root/.github/workflows/"*.yml "$work/record-save/"
  python3 -I - "$work/record-save/record.yml" "$spelling" <<'PY'
import pathlib
import sys
path = pathlib.Path(sys.argv[1])
text = path.read_text()
old = "          save: 'false'\n"
if text.count(old) != 2:
    raise SystemExit("record.yml no longer has two restore-only setups")
path.write_text(text.replace(old, "          " + sys.argv[2] + "\n", 1))
PY
  if out=$(other_saves "$work/record-save"); then
    fail "record.yml with [$spelling] was accepted"
  fi
  [ "$out" = "saves: record.yml:read" ] || fail "record.yml with [$spelling] failed for another reason: $out"
done
printf 'ok   only ci.yml may leave the setup action free to save; nightly and record restore only\n'

cat >"$work/comment-only.yml" <<'EOF'
    - uses: actions/cache@v4
      with:
        key: lean-fixed # ${{ hashFiles('lean-toolchain') }}
        restore-keys: lean-fixed # ${{ hashFiles('lean-toolchain') }}
EOF
read_blocks "$work/comment-only.yml" "comment-only.yml" >"$work/comment-blocks"
grep -q $'BLOCK\tcomment-only.yml setup save lean' "$work/comment-blocks" \
  || fail "comment-only.yml setup save was not read"
if grep -q lean-toolchain "$work/comment-blocks"; then
  fail "comment-only.yml setup save: hashFiles in a trailing comment was accepted"
fi

cleanup_drops() {
  awk '
    /name: Drop restored cheat and mutant logs/ { hit = 1 }
    hit && /if: always\(\)/ { always = 1 }
    hit && /run: rm -rf \.lake\/cheats \.lake\/mutants$/ { run = 1 }
    END { exit !(hit && always && run) }
  ' "$1"
}
cleanup_drops "$root/.github/actions/setup/action.yml" \
  || fail "setup action does not drop restored cheat and mutant logs"
cat >"$work/cleanup-prefix.yml" <<'EOF'
    - name: Drop restored cheat and mutant logs
      if: always()
      run: rm -rf .lake/cheats .lake/mutants-old
EOF
cleanup_drops "$work/cleanup-prefix.yml" \
  && fail "setup action cleanup accepts a mutants-old prefix"

scan_fixture() {
  local blocks=$1
  local label="" section="" if_text="" line seen=0
  while IFS= read -r line || [ -n "$line" ]; do
    case $line in
      BLOCK$'\t'*)
        label=${line#BLOCK$'\t'}
        section=""
        if_text=""
        seen=0
        : >"$work/fx-paths"
        : >"$work/fx-key"
        : >"$work/fx-restore"
        ;;
      PATHS|KEY|RESTORE|IF) section=$line ;;
      RESTORE_SEEN) seen=1 ;;
      END)
        check_block "$label" "$work/fx-paths" "$work/fx-key" "$work/fx-restore" "$if_text" "$seen"
        ;;
      *)
        case $section in
          PATHS) printf '%s\n' "$line" >>"$work/fx-paths" ;;
          KEY) printf '%s\n' "$line" >>"$work/fx-key" ;;
          RESTORE) printf '%s\n' "$line" >>"$work/fx-restore" ;;
          IF) if_text=$line ;;
          *) fail "unexpected cache-block line: $line" ;;
        esac
        ;;
    esac
  done <"$blocks"
}

reject_elan_restore_keys() {
  local name=$1
  local status=0 out
  read_blocks "$work/$name.yml" ".github/actions/setup/action.yml" >"$work/$name.blocks"
  out=$(scan_fixture "$work/$name.blocks" 2>&1) || status=$?
  [ "$status" -ne 0 ] || fail "$name was accepted"
  printf '%s\n' "$out" | grep -F -q "elan cache has restore-keys" \
    || fail "$name failed for another reason: $out"
}

elan_head() {
  local uses=$1 if_text=$2
  cat <<EOF
    - uses: $uses
      if: $if_text
      with:
        path: ~/.elan
        key: elan-\${{ hashFiles('.github/scripts/install-elan.sh', 'eval/diff/lean-toolchain', 'eval/mutants/lean-toolchain', 'eval/score/lean-toolchain', 'examples/acme/lean-toolchain', 'lean-toolchain', 'run/lean-toolchain') }}
EOF
}

save_if_line="inputs.cache == 'true' && inputs.save == 'true' && (github.event_name == 'push' || github.event_name == 'workflow_dispatch') && github.ref == 'refs/heads/main'"
restore_if_line="inputs.cache == 'true' && (inputs.save != 'true' || (github.event_name != 'push' && github.event_name != 'workflow_dispatch') || github.ref != 'refs/heads/main')"
{
  elan_head 'actions/cache/restore@v4' "$restore_if_line"
  printf '        restore-keys: elan-\n'
} >"$work/elan-plain-restore.yml"
{
  elan_head 'actions/cache@v4' "$save_if_line"
  printf '        restore-keys: "elan-"\n'
} >"$work/elan-quoted-save.yml"
{
  elan_head 'actions/cache/restore@v4' "$restore_if_line"
  printf '        restore-keys: "elan-"\n'
} >"$work/elan-quoted-restore.yml"
{
  elan_head 'actions/cache@v4' "$save_if_line"
  printf '        restore-keys: |\n          elan-\n'
} >"$work/elan-block-save.yml"
{
  elan_head 'actions/cache/restore@v4' "$restore_if_line"
  printf '        restore-keys: |\n          elan-\n'
} >"$work/elan-block-restore.yml"
reject_elan_restore_keys elan-plain-restore
reject_elan_restore_keys elan-quoted-save
reject_elan_restore_keys elan-quoted-restore
reject_elan_restore_keys elan-block-save
reject_elan_restore_keys elan-block-restore

cat >"$work/check-action.py" <<'PY'
import os
import sys
sys.dont_write_bytecode = True
sys.path.append(os.environ["MITOS_GATE_DIR"])
import workflow_tree

try:
    doc = workflow_tree.load(sys.argv[1])
except workflow_tree.Refused as error:
    sys.exit(f"reader-refusal: {error}")
steps = doc["runs"]["steps"]
name = "Drop restored cheat and mutant logs"
expected = {
    "name": name,
    "if": "always()",
    "shell": "bash",
    "run": "rm -rf .lake/cheats .lake/mutants",
}
cleanups = [step for step in steps if isinstance(step, dict) and step.get("name") == name]
if len(cleanups) != 1:
    sys.exit("cleanup-missing")
cleanup = cleanups[0]
if cleanup != expected:
    if cleanup.get("if") != "always()":
        sys.exit("cleanup-if")
    if cleanup.get("run") != expected["run"]:
        sys.exit("cleanup-run")
    if cleanup.get("shell") != "bash":
        sys.exit("cleanup-shell")
    sys.exit("cleanup-extra")
def cache_uses(uses):
    return isinstance(uses, str) and "actions/cache" in uses.lower()

def mapping(step):
    body = step.get("with") if isinstance(step, dict) else None
    return body if isinstance(body, dict) else {}

def input_value(body, name):
    for field, value in body.items():
        if isinstance(field, str) and field.lower() == name:
            return value
    return None

lake_at = []
for index, step in enumerate(steps):
    if not isinstance(step, dict) or not cache_uses(step.get("uses")):
        continue
    key = input_value(mapping(step), "key")
    if isinstance(key, str) and key.startswith("lake-"):
        lake_at.append(index)
if len(lake_at) != 2:
    sys.exit("lake-count")
lake_paths = {
    ".lake",
    "core/.lake",
    "examples/acme/.lake",
    "eval/score/.lake",
    "eval/mutants/.lake",
}

def path_lines(body):
    raw = input_value(body, "path")
    if isinstance(raw, list):
        return {str(item).strip() for item in raw if str(item).strip()}
    if not isinstance(raw, str):
        return set()
    return {line.strip() for line in raw.splitlines() if line.strip()}

for index in lake_at:
    if path_lines(mapping(steps[index])) != lake_paths:
        sys.exit("lake-path")
cleanup_at = next(index for index, step in enumerate(steps) if step is cleanup)
if cleanup_at != lake_at[-1] + 1:
    sys.exit("cleanup-place")
exempt = set(lake_at)
for index, step in enumerate(steps):
    if index in exempt or not isinstance(step, dict) or not cache_uses(step.get("uses")):
        continue
    if input_value(mapping(step), "restore-keys") is not None:
        sys.exit("restore-keys")
PY

expect_action() {
  local file=$1 needle=$2
  local status=0 out
  out=$(python3 -I "$work/check-action.py" "$file" 2>&1) || status=$?
  if [ -n "$needle" ]; then
    [ "$status" -ne 0 ] || fail "$file was accepted"
    printf '%s\n' "$out" | grep -F -q -- "$needle" || fail "$file failed for another reason: $out"
  else
    [ "$status" -eq 0 ] || fail "action check failed: $out"
  fi
}

expect_refusal() {
  local file=$1 reason=$2
  local status=0 out
  out=$(python3 -I "$work/check-action.py" "$file" 2>&1) || status=$?
  [ "$status" -ne 0 ] || fail "$file was accepted"
  case $out in
    "reader-refusal: "*": $reason") ;;
    *) fail "$file was not refused by the reader for $reason: $out" ;;
  esac
}

expect_action "$root/.github/actions/setup/action.yml" ""

awk '
  /name: Drop restored cheat and mutant logs/ { hit = 1 }
  hit && !done { print "# " $0; if ($0 ~ /run: rm -rf \.lake\/cheats \.lake\/mutants$/) done = 1; next }
  { print }
' "$root/.github/actions/setup/action.yml" >"$work/cleanup-commented.yml"
expect_action "$work/cleanup-commented.yml" "cleanup-missing"

sed 's|run: rm -rf \.lake/cheats \.lake/mutants|run: "true" # run: rm -rf .lake/cheats .lake/mutants|' \
  "$root/.github/actions/setup/action.yml" >"$work/cleanup-true.yml"
expect_action "$work/cleanup-true.yml" "cleanup-run"

insert_after_elan_key() {
  local n=$1 extra=$2 dest=$3
  awk -v n="$n" -v extra="$extra" '
    { print }
    index($0, "key: elan-") {
      seen++
      if (seen == n) {
        count = split(extra, lines, "\n")
        for (i = 1; i <= count; i++) if (lines[i] != "") print lines[i]
      }
    }
  ' "$root/.github/actions/setup/action.yml" >"$dest"
}

for n in 1 2; do
  insert_after_elan_key "$n" '        "restore-keys": elan-' "$work/elan-qkey-$n.yml"
  expect_refusal "$work/elan-qkey-$n.yml" "non-plain key"
  insert_after_elan_key "$n" "        'restore-keys': elan-" "$work/elan-skey-$n.yml"
  expect_refusal "$work/elan-skey-$n.yml" "non-plain key"
  insert_after_elan_key "$n" '        restore-keys : elan-' "$work/elan-space-$n.yml"
  expect_action "$work/elan-space-$n.yml" "restore-keys"
  insert_after_elan_key "$n" $'        ? restore-keys\n        : elan-' "$work/elan-explicit-$n.yml"
  expect_refusal "$work/elan-explicit-$n.yml" "complex or explicit key"
  insert_after_elan_key "$n" '        Restore-Keys: elan-' "$work/elan-title-$n.yml"
  expect_action "$work/elan-title-$n.yml" "restore-keys"
  insert_after_elan_key "$n" '        RESTORE-KEYS: elan-' "$work/elan-upper-$n.yml"
  expect_action "$work/elan-upper-$n.yml" "restore-keys"
  insert_after_elan_key "$n" '        "Restore-Keys": elan-' "$work/elan-qtitle-$n.yml"
  expect_refusal "$work/elan-qtitle-$n.yml" "non-plain key"
done

awk '
  /name: Drop restored cheat and mutant logs/ { hit = 1 }
  hit && !done && /if: always\(\)/ {
    sub(/if: always\(\)/, "if: success() # if: always()")
    done = 1
  }
  { print }
' "$root/.github/actions/setup/action.yml" >"$work/cleanup-if-comment.yml"
expect_action "$work/cleanup-if-comment.yml" "cleanup-if"

awk '
  /name: Drop restored cheat and mutant logs/ { hit = 1 }
  hit && !done && /shell: bash/ { sub(/shell: bash/, "shell: true {0}"); done = 1 }
  { print }
' "$root/.github/actions/setup/action.yml" >"$work/cleanup-shell.yml"
expect_action "$work/cleanup-shell.yml" "cleanup-shell"

awk '
  /name: Drop restored cheat and mutant logs/ { hit = 1 }
  { print }
  hit && !done && /shell: bash/ { print "      working-directory: /tmp"; done = 1 }
' "$root/.github/actions/setup/action.yml" >"$work/cleanup-workdir.yml"
expect_action "$work/cleanup-workdir.yml" "cleanup-extra"

python3 -I - "$root/.github/actions/setup/action.yml" "$work/cleanup-moved.yml" <<'PY'
import pathlib, sys
text = pathlib.Path(sys.argv[1]).read_text()
marker = "    - name: Drop restored cheat and mutant logs\n"
start = text.index(marker)
rest = text[start + len(marker):]
rel = rest.index("\n    - ")
block = text[start:start + len(marker) + rel + 1]
without = text[:start] + text[start + len(block):]
insert = without.index("    - uses: actions/cache@")
pathlib.Path(sys.argv[2]).write_text(without[:insert] + block + without[insert:])
PY
expect_action "$work/cleanup-moved.yml" "cleanup-place"

python3 -I - "$root/.github/actions/setup/action.yml" "$work/lake-prefix-elan.yml" <<'PY'
import pathlib, sys
text = pathlib.Path(sys.argv[1]).read_text()
marker = "    - name: Drop restored cheat and mutant logs\n"
extra = """    - uses: actions/cache/restore@0057852bfaa89a56745cba8c7296529d2fc39830 # v4.3.0
      if: inputs.cache == 'true'
      with:
        path: ~/.elan
        key: "lake-elan-${{ github.sha }}"
        restore-keys: elan-

"""
pathlib.Path(sys.argv[2]).write_text(text.replace(marker, extra + marker, 1))
PY
expect_action "$work/lake-prefix-elan.yml" "lake-count"

python3 -I - "$work/lake-prefix-elan.yml" "$work" <<'PY'
import pathlib, sys
text = pathlib.Path(sys.argv[1]).read_text()
old = '        key: "lake-elan-${{ github.sha }}"\n'
if text.count(old) != 1:
    raise SystemExit("lake-prefix-elan key line missing")
for name, new in (
    ("lake-prefix-elan-qname", '        "key": lake-elan-${{ github.sha }}\n'),
    ("lake-prefix-elan-folded", "        key: >-\n          lake-elan-${{ github.sha }}\n"),
):
    pathlib.Path(sys.argv[2], name + ".yml").write_text(text.replace(old, new))
PY
expect_refusal "$work/lake-prefix-elan-qname.yml" "non-plain key"
expect_action "$work/lake-prefix-elan-folded.yml" "lake-count"

python3 -I - "$root/.github/actions/setup/action.yml" "$work/uses-case-order.yml" <<'PY'
import pathlib, sys
text = pathlib.Path(sys.argv[1]).read_text()
old = "    - uses: actions/cache/restore@0057852bfaa89a56745cba8c7296529d2fc39830 # v4.3.0\n      if: inputs.cache == 'true' && (inputs.save != 'true' || (github.event_name != 'push' && github.event_name != 'workflow_dispatch') || github.ref != 'refs/heads/main')\n      with:\n        path: |\n          .lake\n"
new = old.replace("actions/cache/restore@", "actions/Cache/restore@", 1)
if old not in text:
    raise SystemExit("lake restore block missing")
text = text.replace(old, new, 1)
marker = "    - name: Drop restored cheat and mutant logs\n"
start = text.index(marker)
rest = text[start + len(marker):]
rel = rest.index("\n    - ")
block = text[start:start + len(marker) + rel + 1]
without = text[:start] + text[start + len(block):]
insert = without.index("    - uses: actions/Cache/restore@")
pathlib.Path(sys.argv[2]).write_text(without[:insert] + block + without[insert:])
PY
expect_action "$work/uses-case-order.yml" "cleanup-place"

python3 -I - "$root/.github/actions/setup/action.yml" "$work/uses-case-elan.yml" <<'PY'
import pathlib, sys
text = pathlib.Path(sys.argv[1]).read_text()
old = "    - uses: actions/cache@0057852bfaa89a56745cba8c7296529d2fc39830 # v4.3.0\n      if: inputs.cache == 'true' && inputs.save == 'true' && (github.event_name == 'push' || github.event_name == 'workflow_dispatch') && github.ref == 'refs/heads/main'\n      with:\n        path: ~/.elan\n"
new = old.replace("actions/cache@", "Actions/Cache@", 1) + "        Restore-Keys: elan-\n"
if old not in text:
    raise SystemExit("elan save block missing")
pathlib.Path(sys.argv[2]).write_text(text.replace(old, new, 1))
PY
expect_action "$work/uses-case-elan.yml" "restore-keys"

python3 -I - "$root/.github/actions/setup/action.yml" "$work/elan-key-squat.yml" <<'PY'
import pathlib, sys
text = pathlib.Path(sys.argv[1]).read_text()
text = text.replace("key: elan-", "key: lake-", 2)
marker = "    - name: Drop restored cheat and mutant logs\n"
lake = text.index("        path: |\n          .lake\n")
step_start = text.rfind("\n    - ", 0, lake) + 1
text = text[:step_start] + text[text.index(marker):]
needle = "        key: lake-${{ hashFiles('.github/scripts/install-elan.sh'"
if text.count(needle) != 2:
    raise SystemExit("squat fixture did not find both elan keys")
text = text.replace(needle, "        restore-keys: elan-\n" + needle)
pathlib.Path(sys.argv[2]).write_text(text)
PY
expect_action "$work/elan-key-squat.yml" "lake-path"

awk '
  { print }
  $0 == "        key: ${{ steps.bwrap.outputs.key }}" { print "        restore-keys: elan-" }
' "$root/.github/actions/setup/action.yml" >"$work/bwrap-restore-keys.yml"
expect_action "$work/bwrap-restore-keys.yml" "restore-keys"

mkdir -p "$work/no-gate/.github/scripts"
cp "${BASH_SOURCE[0]}" "$work/no-gate/.github/scripts/cache-key.test.sh"
if out=$(bash "$work/no-gate/.github/scripts/cache-key.test.sh" 2>&1); then
  fail "a checkout without mitos-gate was accepted"
fi
[ "$out" = "FAIL no mitos-gate at .lake/build/bin: run lake build first" ] \
  || fail "a checkout without mitos-gate failed for another reason: $out"

file_n=$(wc -l <"$work/expected" | tr -d ' ')
elan_n=$(wc -l <"$work/expected-elan-files" | tr -d ' ')
printf 'ok   cache key: %s blocks, lake hashes %s files, elan hashes %s files\n' "$block_n" "$file_n" "$elan_n"
printf 'ok   cache saves: setup action only, and only on a push or a manual run on main\n'
