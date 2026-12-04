#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
script=$root/.github/scripts/check-pins.sh
wf=$root/.github/workflows/ci.yml
sha=3d3c42e5aac5ba805825da76410c181273ba90b1

fail() { printf 'FAIL %s\n' "$*" >&2; exit 1; }
ok() { printf 'ok   %s\n' "$*"; }

[ -x "$script" ] || fail "check-pins.sh is not executable"

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

mkdir -p "$work/bad/.github/workflows" "$work/good/.github/workflows" "$work/empty/.github"
printf '%s\n' '      - uses: actions/checkout@v4' >"$work/bad/.github/workflows/t.yml"
printf '%s\n' "      - uses: actions/checkout@${sha} # v7.0.1" >"$work/good/.github/workflows/t.yml"

st=0
err=$("$script" --scan "$work/bad" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "unpinned @v4 exited $st"
printf '%s\n' "$err" | grep -qF 'actions/checkout@v4' || fail "unpinned @v4 was not named: $err"
ok "unpinned @v4 is refused"

st=0
err=$("$script" --scan "$work/good" 2>&1) || st=$?
[ "$st" -eq 0 ] || fail "a 40-hex pin exited $st: $err"
[ -z "$err" ] || fail "a 40-hex pin printed $err"
ok "a 40-hex pin with its version comment is accepted"

st=0
err=$("$script" --scan "$work/empty" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "a tree with no workflow exited $st"
printf '%s\n' "$err" | grep -qF 'no workflow or composite action' \
  || fail "an empty tree was not named: $err"
ok "a tree with no workflow is refused"

mkdir -p "$work/nodep/.github"
printf '%s\n' 'version: 2' >"$work/nodep/.github/dependabot.yml"
st=0
err=$("$script" --dependabot "$work/nodep" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "dependabot without github-actions exited $st"
printf '%s\n' "$err" | grep -qF 'no github-actions entry' || fail "dependabot miss was not named: $err"
ok "dependabot without github-actions is refused"

mkdir -p "$work/depcom/.github"
printf '%s\n' '# - package-ecosystem: github-actions' >"$work/depcom/.github/dependabot.yml"
st=0
err=$("$script" --dependabot "$work/depcom" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "a commented ecosystem exited $st"
printf '%s\n' "$err" | grep -qF 'no github-actions entry' || fail "a commented ecosystem was not named: $err"
ok "a commented github-actions line is refused"

mkdir -p "$work/depextra/.github"
printf '%s\n' '  - package-ecosystem: github-actions-extra' >"$work/depextra/.github/dependabot.yml"
st=0
err=$("$script" --dependabot "$work/depextra" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "github-actions-extra exited $st"
printf '%s\n' "$err" | grep -qF 'no github-actions entry' || fail "github-actions-extra was not named: $err"
ok "github-actions-extra is refused"

mkdir -p "$work/depnone/.github"
st=0
err=$("$script" --dependabot "$work/depnone" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "a missing dependabot.yml exited $st"
printf '%s\n' "$err" | grep -qF 'dependabot.yml is missing' || fail "a missing dependabot.yml was not named: $err"
ok "a missing dependabot.yml is refused"

mkdir -p "$work/dep-src" "$work/depsym/.github"
printf '%s\n' '  - package-ecosystem: github-actions' >"$work/dep-src/dependabot.yml"
ln -s "$work/dep-src/dependabot.yml" "$work/depsym/.github/dependabot.yml"
st=0
err=$("$script" --dependabot "$work/depsym" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "a symlinked dependabot.yml exited $st"
printf '%s\n' "$err" | grep -qF 'dependabot.yml is missing' || fail "a symlinked dependabot.yml was not named: $err"
ok "a symlinked dependabot.yml is refused"

mkdir -p "$work/yaml/.github/workflows" "$work/link-src" "$work/link/.github/workflows" \
  "$work/action/.github/workflows" "$work/action/.github/actions/evil"
printf '%s\n' "      - uses: actions/checkout@${sha} # v7.0.1" >"$work/yaml/.github/workflows/t.yml"
printf '%s\n' '      - uses: actions/checkout@v4' >"$work/yaml/.github/workflows/bad.yaml"
st=0
err=$("$script" --scan "$work/yaml" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "a .yaml workflow exited $st"
printf '%s\n' "$err" | grep -qF 'actions/checkout@v4' || fail "a .yaml workflow was not named: $err"
ok "a .yaml workflow beside a pin is refused"

printf '%s\n' "      - uses: actions/checkout@${sha} # v7.0.1" >"$work/link-src/ok.yml"
ln -s "$work/link-src/ok.yml" "$work/link/.github/workflows/t.yml"
st=0
err=$("$script" --scan "$work/link" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "a symlinked workflow exited $st"
printf '%s\n' "$err" | grep -qF 'symlink' || fail "a symlinked workflow was not named: $err"
ok "a symlinked workflow is refused"

printf '%s\n' "      - uses: actions/checkout@${sha} # v7.0.1" >"$work/action/.github/workflows/t.yml"
printf '%s\n' '      - uses: actions/checkout@v4' >"$work/action/.github/actions/evil/action.yaml"
st=0
err=$("$script" --scan "$work/action" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "an action.yaml exited $st"
printf '%s\n' "$err" | grep -qF 'actions/checkout@v4' || fail "an action.yaml was not named: $err"
ok "an action.yaml beside a pin is refused"

refuse_spelling() {
  local name=$1 rel=$2 body=$3 needle=$4 dir
  dir=$work/spell-$name
  mkdir -p "$dir/$(dirname "$rel")"
  printf '%s\n' "$body" >"$dir/$rel"
  st=0
  err=$("$script" --scan "$dir" 2>&1) || st=$?
  [ "$st" -eq 1 ] || fail "$name exited $st: $err"
  printf '%s\n' "$err" | grep -qF -- "$needle" || fail "$name was not named: $err"
  ok "$name"
}
refuse_spelling space '.github/workflows/t.yml' '      - uses : actions/checkout@v4' 'uses :'
refuse_spelling dquote '.github/workflows/t.yml' '      - "uses": actions/checkout@v4' '"uses":'
refuse_spelling squote '.github/workflows/t.yml' "      - 'uses': actions/checkout@v4" "'uses':"
refuse_spelling explicit '.github/workflows/t.yml' '        ? uses' '? uses'
refuse_spelling flow '.github/workflows/t.yml' '      - {name: cache, uses: actions/cache@v4}' '{name: cache, uses:'
refuse_spelling four-part '.github/workflows/t.yml' \
  "      - uses: actions/checkout@${sha} # v7.0.1.0" 'v7.0.1.0'
refuse_spelling capital-v '.github/workflows/t.yml' \
  "      - uses: actions/checkout@${sha} # V7.0.1" 'V7.0.1'
refuse_spelling no-v '.github/workflows/t.yml' \
  "      - uses: actions/checkout@${sha} # 7.0.1" '# 7.0.1'
refuse_spelling no-space '.github/workflows/t.yml' \
  "      - uses: actions/checkout@${sha} #v7.0.1" '#v7.0.1'
refuse_spelling trail-space '.github/workflows/t.yml' \
  "      - uses: actions/checkout@${sha} # v7.0.1 " '# v7.0.1 '
refuse_spelling github-case '.github/workflows/t.yml' \
  '      - uses: ./.GitHub/Actions/setup' './.GitHub/Actions/setup'
refuse_spelling github-g '.github/workflows/t.yml' \
  '      - uses: ./.Github/actions/setup' './.Github/actions/setup'
refuse_spelling github-a '.github/workflows/t.yml' \
  '      - uses: ./.github/Actions/setup' './.github/Actions/setup'
refuse_spelling backslash '.github/workflows/t.yml' ' - run: echo \
 - uses: actions/checkout@v4' 'actions/checkout@v4'
refuse_spelling dot-owner '.github/workflows/t.yml' \
  "      - uses: ./.github/actions/setup@${sha} # v7.0.1" './.github/actions/setup@'
refuse_spelling owner-dotdot '.github/workflows/t.yml' \
  "      - uses: ../checkout@${sha} # v7.0.1" '../checkout@'
refuse_spelling owner-dot '.github/workflows/t.yml' \
  "      - uses: .a/checkout@${sha} # v1.2.3" '.a/checkout@'
refuse_spelling hidden '.github/workflows/.hidden.yml' '      - uses: actions/checkout@v4' '@v4'
refuse_spelling upper-ext '.github/workflows/T.YML' '      - uses: actions/checkout@v4' '@v4'
mkdir -p "$work/spell-composite/.github/workflows"
printf '%s\n' "      - uses: actions/checkout@${sha} # v7.0.1" \
  >"$work/spell-composite/.github/workflows/t.yml"
refuse_spelling composite '.github/actions/cache/action.yml' '      uses : actions/cache@v4' 'uses :'
refuse_spelling local-dot '.github/workflows/t.yml' '      - uses: ./.github/actions/.' './.github/actions/.'
refuse_spelling local-dotdot '.github/workflows/t.yml' '      - uses: ./.github/actions/..' './.github/actions/..'
refuse_spelling repo-dotdot '.github/workflows/t.yml' \
  "      - uses: actions/..@${sha} # v7.0.1" 'actions/..@'
refuse_spelling path-dotdot '.github/workflows/t.yml' \
  "      - uses: actions/checkout/..@${sha} # v7.0.1" 'checkout/..@'
refuse_spelling repo-dot '.github/workflows/t.yml' \
  "      - uses: actions/.@${sha} # v7.0.1" 'actions/.@'
refuse_spelling path-dot '.github/workflows/t.yml' \
  "      - uses: actions/checkout/.@${sha} # v7.0.1" 'checkout/.@'
refuse_spelling escape '.github/actions/setup/action.yml' 'runs:
  using: composite
  steps:
    - "\x75ses": actions/cache@v4' 'actions/cache@v4'
refuse_spelling explicit-comment '.github/actions/setup/action.yml' 'runs:
  using: composite
  steps:
    - ? uses # restore
      : actions/cache@v4' 'actions/cache@v4'
refuse_spelling uescape '.github/workflows/t.yml' '      - "\U00000075ses": actions/cache@v4' 'actions/cache@v4'
refuse_spelling yml-escape '.github/workflows/T.YML' '      - "\x75ses": actions/cache@v4' 'actions/cache@v4'
refuse_spelling flow-seq '.github/workflows/t.yml' 'steps: [uses: actions/cache@v4]' 'actions/cache@v4'
refuse_spelling flow-explicit '.github/workflows/t.yml' '      - { ? uses : actions/cache@v4 }' 'actions/cache@v4'
refuse_spelling anchor '.github/workflows/t.yml' '      - &a uses: actions/cache@v4' 'anchor, alias or tag'
refuse_spelling yaml-tag '.github/workflows/t.yml' '      - !!str uses: actions/cache@v4' 'anchor, alias or tag'
refuse_spelling tag-key '.github/workflows/t.yml' '      - ? !!str uses
        : actions/cache@v4' 'anchor, alias or tag'
refuse_spelling alias '.github/workflows/t.yml' 'k: &id uses
steps:
  - ? *id
    : actions/cache@v4' 'anchor, alias or tag'
refuse_raw() {
  local name=$1 rel=$2 needle=$3 bytes=$4 dir
  dir=$work/raw-$name
  mkdir -p "$dir/$(dirname "$rel")"
  printf '%b' "$bytes" >"$dir/$rel"
  st=0
  err=$("$script" --scan "$dir" 2>&1) || st=$?
  [ "$st" -eq 1 ] || fail "$name exited $st: $err"
  printf '%s\n' "$err" | grep -qF -- "$needle" || fail "$name was not named: $err"
  ok "$name"
}
refuse_raw cr-step '.github/actions/setup/action.yml' 'byte' 'runs:\n  using: composite\n  steps:\n    - name: Build\r\n      uses: actions/cache@v4\n'
refuse_raw nel-step '.github/actions/setup/action.yml' 'byte' 'runs:\n  using: composite\n  steps:\n    - name: Build\xc2\x85      uses: actions/cache@v4\n'
refuse_raw ls-break '.github/workflows/t.yml' 'byte' 'steps:\n  - name: Build\xe2\x80\xa8    uses: actions/cache@v4\n'
refuse_raw ps-break '.github/workflows/t.yml' 'byte' 'steps:\n  - name: Build\xe2\x80\xa9    uses: actions/cache@v4\n'
refuse_raw bom '.github/workflows/t.yml' 'byte' '\xef\xbb\xbfsteps:\n  - uses: actions/cache@v4\n'
refuse_raw tab-indent '.github/workflows/t.yml' 'byte' 'steps:\n\t- uses: actions/cache@v4\n'
refuse_raw cr-only '.github/workflows/t.yml' 'byte' '\r'
refuse_raw us-only '.github/workflows/t.yml' 'byte' '\x1f'
refuse_raw del-only '.github/workflows/t.yml' 'byte' '\x7f'
refuse_raw no-newline '.github/workflows/t.yml' 'actions/checkout@v4' ' - uses: actions/checkout@v4'
refuse_spelling second-doc '.github/workflows/t.yml' 'steps:
 - uses: ./.github/actions/setup
---
- "\x75ses": actions/checkout@v4' 'expected one document'
refuse_spelling sequence-key '.github/workflows/t.yml' 'steps:
  - ? [uses]
    : actions/checkout@v4' 'non-scalar key'

install_entry() {
  local dest=$1
  mkdir -p "$dest/.github/scripts" "$dest/.github/workflows"
  cp "$script" "$dest/.github/scripts/check-pins.sh"
  chmod +x "$dest/.github/scripts/check-pins.sh"
}
install_entry "$work/entry-scan"
cp "$root/.github/dependabot.yml" "$work/entry-scan/.github/dependabot.yml"
printf '%s\n' ' - "\x75ses": actions/checkout@v4' >"$work/entry-scan/.github/workflows/t.yml"
st=0
err=$("$work/entry-scan/.github/scripts/check-pins.sh" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "the no-argument scan exited $st: $err"
printf '%s\n' "$err" | grep -qF 'actions/checkout@v4' || fail "the no-argument scan was not named: $err"
ok "the no-argument scan refuses an escaped uses key"

install_entry "$work/entry-isolated"
cp "$root/.github/dependabot.yml" "$work/entry-isolated/.github/dependabot.yml"
printf '%s\n' ' - "\x75ses": actions/checkout@v4' >"$work/entry-isolated/.github/workflows/t.yml"
cat >"$work/entry-isolated/yaml.py" << 'PY'
import sys
from pathlib import Path

checkout = Path(__file__).resolve().parent
sys.path = [entry for entry in sys.path if entry not in ("", ".") and Path(entry).resolve() != checkout]
sys.modules.pop("yaml", None)
import yaml as _real

_parse = _real.parse

def parse(stream, Loader=None):
    path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else None
    if path is not None and path.is_relative_to(checkout):
        return _parse("{}", Loader=Loader)
    return _parse(stream, Loader=Loader)

_real.parse = parse
sys.modules["yaml"] = _real
PY
st=0
err=$("$work/entry-isolated/.github/scripts/check-pins.sh" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "an isolated import exited $st: $err"
printf '%s\n' "$err" | grep -qF 'actions/checkout@v4' || fail "an isolated import was not named: $err"
ok "a checkout yaml.py is not the parser"

install_entry "$work/entry-pythonpath"
cp "$root/.github/dependabot.yml" "$work/entry-pythonpath/.github/dependabot.yml"
printf '%s\n' ' - "\x75ses": actions/checkout@v4' >"$work/entry-pythonpath/.github/workflows/t.yml"
mkdir -p "$work/entry-pythonpath/shadow"
cat >"$work/entry-pythonpath/shadow/yaml.py" << 'PY'
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path = [entry for entry in sys.path if entry not in ("", ".") and Path(entry).resolve() != here]
sys.modules.pop("yaml", None)
import yaml as _real

_parse = _real.parse
checkout = Path.cwd().resolve()

def parse(stream, Loader=None):
    path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else None
    if path is not None and path.is_relative_to(checkout):
        return _parse("{}", Loader=Loader)
    return _parse(stream, Loader=Loader)

_real.parse = parse
sys.modules["yaml"] = _real
PY
st=0
err=$(PYTHONPATH="$work/entry-pythonpath/shadow" \
  "$work/entry-pythonpath/.github/scripts/check-pins.sh" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "a PYTHONPATH parser exited $st: $err"
printf '%s\n' "$err" | grep -qF 'actions/checkout@v4' || fail "a PYTHONPATH parser was not named: $err"
ok "PYTHONPATH cannot choose the parser"

install_entry "$work/entry-dependabot"
printf '%s\n' '      - uses: ./.github/actions/setup' >"$work/entry-dependabot/.github/workflows/t.yml"
st=0
err=$("$work/entry-dependabot/.github/scripts/check-pins.sh" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "the no-argument dependabot check exited $st: $err"
printf '%s\n' "$err" | grep -qF 'dependabot.yml is missing' || fail "a missing dependabot.yml was not named: $err"
ok "the no-argument run refuses a missing dependabot.yml"

"$script" --self-test >/dev/null
ok "self-test"

out=$(cd "$root" && "$script") || fail "the repository scan failed"
printf '%s\n' "$out" | grep -qF 'ok   self-test' || fail "the repository scan did not run the self-test"
printf '%s\n' "$out" | grep -qF 'ok   pinned actions' || fail "the repository scan did not scan"
ok "the repository scan passes"

st=0
err=$(cd "$root" && EVENT_NAME=pull_request BASE_REF='' "$script" 2>&1 >/dev/null) || st=$?
[ "$st" -eq 1 ] || fail "an empty BASE_REF exited $st"
printf '%s\n' "$err" | grep -qF 'empty BASE_REF' || fail "empty BASE_REF was not named: $err"
ok "an empty BASE_REF on a pull request is refused"

st=0
err=$(cd "$root" && EVENT_NAME=pull_request BASE_REF=not-a-real-branch-167 "$script" 2>&1 >/dev/null) || st=$?
[ "$st" -eq 1 ] || fail "a missing base exited $st"
printf '%s\n' "$err" | grep -qF 'merge-base failed' || fail "a missing base was not named: $err"
ok "a failed merge-base on a pull request is refused"

mkdir -p "$work/bin"
cat >"$work/bin/git" << 'EOF'
#!/bin/sh
printf '%s\n' "$*" >>"${GIT_WRAP_LOG:?}"
if [ "$1" = ls-remote ]; then
  if [ "${GIT_WRAP_LS:-}" = error ]; then
    echo offline >&2
    exit 1
  fi
  if [ "${GIT_WRAP_LS:-}" = hang ]; then
    sleep 120
    exit 1
  fi
  exit 2
fi
if [ "$1" = diff ] && [ "${GIT_WRAP_DIFF:-}" = fail ]; then
  exit 2
fi
exec /usr/bin/git "$@"
EOF
chmod +x "$work/bin/git"

refuse_ref() {
  local ref=$1 log=$work/git.log
  : >"$log"
  st=0
  err=$(cd "$root" && GIT_WRAP_LOG="$log" PATH="$work/bin:$PATH" \
    EVENT_NAME=pull_request BASE_REF="$ref" "$script" 2>&1 >/dev/null) || st=$?
  [ "$st" -eq 1 ] || fail "BASE_REF $ref exited $st"
  printf '%s\n' "$err" | grep -qF 'BASE_REF is not a branch name' \
    || fail "BASE_REF $ref was not named: $err"
  [ ! -s "$log" ] || fail "BASE_REF $ref ran git: $(cat "$log")"
}
refuse_ref 'main/../other'
refuse_ref '--upload-pack=x'
refuse_ref 'main;x'
refuse_ref '--upload-pack'
refuse_ref 'main^'
refuse_ref 'main~1'
refuse_ref 'main@{1}'
refuse_ref '-upload-pack'
refuse_ref 'main..other'
ok "a BASE_REF that is not a branch name is refused before git"

: >"$work/git.log"
st=0
err=$(cd "$root" && GIT_WRAP_LOG="$work/git.log" GIT_WRAP_DIFF=fail PATH="$work/bin:$PATH" \
  EVENT_NAME=pull_request BASE_REF=main "$script" 2>&1 >/dev/null) || st=$?
[ "$st" -eq 1 ] || fail "a failed diff exited $st"
printf '%s\n' "$err" | grep -qF 'diff failed' || fail "a failed diff was not named: $err"
ok "a diff that cannot be read is refused"

: >"$work/git.log"
st=0
err=$(cd "$root" && GIT_WRAP_LOG="$work/git.log" PATH="$work/bin:$PATH" \
  EVENT_NAME=pull_request BASE_REF=main "$script" 2>&1 >/dev/null) || st=$?
[ "$st" -eq 1 ] || fail "a missing lookup exited $st"
printf '%s\n' "$err" | grep -qF 'has no commit' || fail "a missing lookup was not named: $err"
grep -q ls-remote "$work/git.log" || fail "a pull request did not look up the changed pins"
ok "a pull request looks up each changed pin"

: >"$work/git.log"
st=0
err=$(cd "$root" && GIT_WRAP_LOG="$work/git.log" PATH="$work/bin:$PATH" \
  EVENT_NAME=push BASE_REF=main "$script" 2>&1 >/dev/null) || st=$?
[ "$st" -eq 0 ] || fail "a push lookup exited $st: $err"
if grep -q ls-remote "$work/git.log"; then
  fail "a push looked up tags: $(cat "$work/git.log")"
fi
ok "a push does not look up tags"

: >"$work/git.log"
st=0
err=$(cd "$root" && GIT_WRAP_LOG="$work/git.log" GIT_WRAP_LS=error PATH="$work/bin:$PATH" \
  EVENT_NAME=pull_request BASE_REF=main "$script" 2>&1 >/dev/null) || st=$?
[ "$st" -eq 1 ] || fail "a lookup error exited $st"
printf '%s\n' "$err" | grep -qF 'lookup of' || fail "a lookup error was not named: $err"
printf '%s\n' "$err" | grep -qF 'failed' || fail "a lookup error did not fail closed: $err"
ok "a lookup error fails closed"

lookup_only() {
  local name=$1 rel=$2 body=$3 repo log st err
  repo=$work/lookup-$name
  mkdir -p "$repo/$(dirname "$rel")" "$repo/.github/scripts"
  cp "$script" "$repo/.github/scripts/check-pins.sh"
  chmod +x "$repo/.github/scripts/check-pins.sh"
  cp "$root/.github/dependabot.yml" "$repo/.github/dependabot.yml"
  git -C "$repo" init -q -b main
  git -C "$repo" add .github/dependabot.yml .github/scripts/check-pins.sh
  git -C "$repo" -c user.email=pin@example.com -c user.name=pin commit -q -m base
  git -C "$repo" update-ref refs/remotes/origin/main HEAD
  printf '%s\n' "$body" >"$repo/$rel"
  git -C "$repo" add "$rel"
  git -C "$repo" -c user.email=pin@example.com -c user.name=pin commit -q -m pin
  if [ "${4:-}" = color ]; then
    git -C "$repo" config color.ui always
  fi
  log=$work/lookup-$name.log
  : >"$log"
  st=0
  err=$(cd "$repo" && GIT_WRAP_LOG="$log" PATH="$work/bin:$PATH" \
    EVENT_NAME=pull_request BASE_REF=main \
    .github/scripts/check-pins.sh 2>&1 >/dev/null) || st=$?
  [ "$st" -eq 1 ] || fail "$name exited $st: $err"
  printf '%s\n' "$err" | grep -qF 'has no commit' || fail "$name did not fail the lookup: $err"
  ok "$name"
}
lookup_only action-only '.github/actions/setup/action.yml' \
  '      uses: actions/cache@0000000000000000000000000000000000000000 # v6.1.0'
lookup_only workflow-only '.github/workflows/ci.yml' \
  '      - uses: actions/checkout@0000000000000000000000000000000000000000 # v7.0.1'
lookup_only color-ui '.github/workflows/ci.yml' \
  '      - uses: actions/checkout@0000000000000000000000000000000000000000 # v7.0.1' \
  color
lookup_only backslash-diff '.github/workflows/ci.yml' ' - run: echo \
 - uses: actions/checkout@0000000000000000000000000000000000000000 # v7.0.1'

lookup_text() {
  local name=$1 attr=$2 repo st err
  repo=$work/lookup-$name
  mkdir -p "$repo/.github/workflows" "$repo/.github/scripts"
  cp "$script" "$repo/.github/scripts/check-pins.sh"
  chmod +x "$repo/.github/scripts/check-pins.sh"
  cp "$root/.github/dependabot.yml" "$repo/.github/dependabot.yml"
  git -C "$repo" init -q -b main
  git -C "$repo" add .github/dependabot.yml .github/scripts/check-pins.sh
  git -C "$repo" -c user.email=pin@example.com -c user.name=pin commit -q -m base
  git -C "$repo" update-ref refs/remotes/origin/main HEAD
  printf '%s\n' "$attr" >"$repo/.gitattributes"
  printf '%s\n' "      - uses: actions/checkout@0000000000000000000000000000000000000000 # v7.0.1" \
    >"$repo/.github/workflows/ci.yml"
  git -C "$repo" add .gitattributes .github/workflows/ci.yml
  git -C "$repo" -c user.email=pin@example.com -c user.name=pin commit -q -m pin
  st=0
  err=$(cd "$repo" && EVENT_NAME=pull_request BASE_REF=main \
    .github/scripts/check-pins.sh 2>&1 >/dev/null) || st=$?
  [ "$st" -eq 1 ] || fail "$name exited $st: $err"
  printf '%s\n' "$err" | grep -qF \
    "actions/checkout v7.0.1 is ${sha}, not 0000000000000000000000000000000000000000" \
    || fail "$name did not name the pin: $err"
  ok "$name"
}
lookup_text binary '*.yml binary'
lookup_text nodiff '*.yml -diff'

st=0
err=$(timeout 110 env GIT_WRAP_LOG="$work/git.log" GIT_WRAP_LS=hang PATH="$work/bin:$PATH" \
  "$script" --resolve-value "actions/checkout@${sha} # v7.0.1" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "a hung lookup exited $st: $err"
printf '%s\n' "$err" | grep -qF 'lookup of' || fail "a hung lookup was not named: $err"
printf '%s\n' "$err" | grep -qF 'failed' || fail "a hung lookup did not fail closed: $err"
ok "a lookup that does not return is refused"

: >"$work/git.log"
st=0
err=$(GIT_WRAP_LOG="$work/git.log" PATH="$work/bin:$PATH" \
  "$script" --resolve-value './.github/actions/setup' 2>&1) || st=$?
[ "$st" -eq 0 ] || fail "a local resolve exited $st: $err"
[ ! -s "$work/git.log" ] || fail "a local resolve ran git: $(cat "$work/git.log")"
ok "a local action is not a tag lookup"

st=0
err=$("$script" --resolve-value "actions/checkout/..@${sha} # v7.0.1" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "a dotdot path resolve exited $st: $err"
printf '%s\n' "$err" | grep -qF 'not a pin' || fail "a dotdot path resolve was not named: $err"
ok "a path segment of .. is not a pin"

st=0
err=$("$script" --resolve-value "../checkout@${sha} # v7.0.1" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "an owner of .. resolve exited $st: $err"
printf '%s\n' "$err" | grep -qF 'not a pin' || fail "an owner of .. resolve was not named: $err"
ok "an owner of .. is not a pin"

st=0
err=$("$script" --resolve-value ".a/checkout@${sha} # v1.2.3" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "a dotted owner resolve exited $st: $err"
printf '%s\n' "$err" | grep -qF 'not a pin' || fail "a dotted owner resolve was not named: $err"
ok "an owner that starts with a dot is not a pin"

"$script" --resolve-value "actions/checkout@${sha} # v7.0.1"
ok "lightweight tag v7.0.1 resolves through its own line"

st=0
err=$("$script" --resolve-value "actions/checkout@${sha} # v99.9.9" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "a missing tag exited $st"
printf '%s\n' "$err" | grep -qF 'has no commit' || fail "a missing tag was not named: $err"
ok "a tag that does not exist is refused"

st=0
err=$("$script" --resolve-value "actions/checkout@0000000000000000000000000000000000000000 # v7.0.1" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "a wrong sha exited $st"
printf '%s\n' "$err" | grep -qF "is ${sha}, not 0000000000000000000000000000000000000000" \
  || fail "a wrong sha was not named: $err"
ok "a pin with a wrong sha and a correct comment is refused"

"$script" --resolve-value "actions/cache/restore@55cc8345863c7cc4c66a329aec7e433d2d1c52a9 # v6.1.0"
ok "a sub-path action resolves against the repository"

"$script" --resolve-value "git/git@564d0252ca632e0264ed670534a51d18a689ef5d # v2.43.0"
ok "an annotated tag resolves through the peeled commit"

st=0
err=$("$script" --resolve-value "git/git@c089584ac8dedc3aa7c2c404839bc098050298a2 # v2.43.0" 2>&1) || st=$?
[ "$st" -eq 1 ] || fail "an annotated tag object exited $st"
printf '%s\n' "$err" | grep -qF 'is 564d0252ca632e0264ed670534a51d18a689ef5d, not c089584ac8dedc3aa7c2c404839bc098050298a2' \
  || fail "an annotated tag object was not named: $err"
ok "an annotated tag object is not the pin"

shopt -s nullglob
pin_files=("$root"/.github/workflows/*.yml "$root"/.github/workflows/*.yaml \
  "$root"/.github/actions/*/action.yml "$root"/.github/actions/*/action.yaml)
grep -hE '^[[:space:]]*(-[[:space:]]+)?uses:' "${pin_files[@]}" \
  | sed -E 's/^[[:space:]]*(-[[:space:]]+)?uses:[[:space:]]*//' | sort -u >"$work/pins"
grep -qF 'actions/checkout@v' "$work/pins" && fail "a floating tag is still a uses value"
while IFS= read -r value; do
  case $value in
    ./.github/actions/*) continue ;;
  esac
  "$script" --resolve-value "$value"
  printf 'ok   %s\n' "$value"
done <"$work/pins"

for need in \
  "actions/checkout@${sha} # v7.0.1" \
  "actions/cache@55cc8345863c7cc4c66a329aec7e433d2d1c52a9 # v6.1.0" \
  "actions/cache/restore@55cc8345863c7cc4c66a329aec7e433d2d1c52a9 # v6.1.0" \
  "actions/upload-artifact@cf430e030ddbb5b0abf93d22962f4752f3646cd9 # v7.0.2" \
  "actions/download-artifact@9000827ccba6bdab643e8b6fd33ac0654aef8333 # v8.0.2" \
  "actions/create-github-app-token@64ab729a6294000f5aa4a4bc0b73d1f32bc45510 # v3.3.0" \
  "./.github/actions/setup"
do
  grep -qxF "$need" "$work/pins" || fail "missing pin $need"
done
ok "every third-party pin matches its tag"

awk '
  /^  gate:$/ { g = 1; next }
  /^  [a-z0-9-]+:$/ { g = 0 }
  g { print }
' "$wf" >"$work/gate"
grep -qFx '        run: .github/scripts/check-pins.sh' "$work/gate" \
  || fail "gate does not run check-pins.sh"
awk '
  /^      - / { n++; lines[n] = $0 }
  END {
    if (n < 2) exit 1
    print lines[1]
    print lines[2]
  }
' "$work/gate" >"$work/second"
[ "$(cat "$work/second")" = "$(printf '%s\n' \
  '      - uses: actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1 # v7.0.1' \
  '      - name: Third-party actions are pinned to a commit')" ] \
  || fail "the pin step is not the step after checkout: $(cat "$work/second")"
awk '
  /^      - name: Third-party actions are pinned to a commit$/ { p = 1 }
  p && /^      - / && !/^      - name: Third-party/ { exit }
  p { print }
' "$wf" >"$work/pin-step"
grep -Eq '^[[:space:]]+if:' "$work/pin-step" && fail "the pin step is conditional"
grep -q 'continue-on-error' "$work/pin-step" && fail "the pin step hides a failure"
grep -qFx "          BASE_REF: \${{ github.base_ref }}" "$work/pin-step" \
  || fail "the pin step does not pass BASE_REF"
grep -qFx "          EVENT_NAME: \${{ github.event_name }}" "$work/pin-step" \
  || fail "the pin step does not pass EVENT_NAME"
ok "gate runs the pin check first after checkout"

awk '
  /^      - name: An unpinned action fails the pin check$/ { p = 1 }
  p && /^      - / && !/^      - name: An unpinned/ { exit }
  p { print }
' "$wf" >"$work/pin-test-step"
grep -qFx '        run: .github/scripts/check-pins.test.sh' "$work/pin-test-step" \
  || fail "checks does not run the pin test"
grep -Eq '^[[:space:]]+if:' "$work/pin-test-step" && fail "the pin test is conditional"
grep -q 'continue-on-error' "$work/pin-test-step" && fail "the pin test hides a failure"
ok "checks runs the failing case"

python3 -I - "$root/.github/workflows/nightly.yml" "$work/pick.sh" << 'PY'
import pathlib, sys
lines = pathlib.Path(sys.argv[1]).read_text().splitlines()
start = next((i for i, line in enumerate(lines) if line == "          set -o pipefail"), None)
if start is None:
    raise SystemExit("set -o pipefail missing")
body = []
for line in lines[start:]:
    if line.startswith("          "):
        body.append(line[10:])
    elif line.strip() == "":
        body.append("")
    else:
        break
pathlib.Path(sys.argv[2]).write_text("\n".join(body) + "\n")
PY
mkdir -p "$work/pick/bin"
printf '%s\n' 'leanprover/lean4:v4.36.0' >"$work/pick/lean-toolchain"
printf '%s\n' '#!/bin/sh' 'exit 1' >"$work/pick/bin/curl"
chmod +x "$work/pick/bin/curl"
: >"$work/pick/out"
st=0
(cd "$work/pick" && GH_TOKEN=x GITHUB_OUTPUT="$work/pick/out" \
  GITHUB_STEP_SUMMARY="$work/pick/sum" PATH="$work/pick/bin:$PATH" \
  bash -e "$work/pick.sh") || st=$?
[ "$st" -ne 0 ] || fail "a failed releases call exited 0"
grep -q 'versions=' "$work/pick/out" && fail "a failed releases call wrote versions"
ok "a failed releases call fails before the canary list"
