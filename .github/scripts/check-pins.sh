#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
local_re='^\./\.github/actions/[A-Za-z0-9_-][A-Za-z0-9_.-]*$'
pin_re='^[A-Za-z0-9_-][A-Za-z0-9_.-]*/([A-Za-z0-9_-]|[A-Za-z0-9_-][A-Za-z0-9_.-]|[.][A-Za-z0-9_-]|[A-Za-z0-9_.-]{3,})(/([A-Za-z0-9_-]|[A-Za-z0-9_-][A-Za-z0-9_.-]|[.][A-Za-z0-9_-]|[A-Za-z0-9_.-]{3,}))*@[0-9a-f]{40} # v[0-9]+\.[0-9]+\.[0-9]+$'

die() { printf 'check-pins: %s\n' "$*" >&2; exit 1; }

is_local() { [[ $1 =~ $local_re ]]; }
is_pin() { [[ $1 =~ $pin_re ]]; }

odd_uses() {
  local line=$1
  local space_re='^[[:space:]]*(-[[:space:]]+)?uses[[:space:]]+:'
  local quote_re='^[[:space:]]*(-[[:space:]]+)?["'\'']uses["'\''][[:space:]]*:'
  local explicit_re='^[[:space:]]*\?[[:space:]]*["'\'']?uses["'\'']?[[:space:]]*$'
  local flow_re='[{,][[:space:]]*["'\'']?uses["'\'']?[[:space:]]*:'
  [[ $line =~ $space_re || $line =~ $quote_re || $line =~ $explicit_re || $line =~ $flow_re ]]
}

cross_check() {
  local file=$1 st=0 err
  err=$(python3 -I - "$file" << 'PY'
import re
import sys

import yaml

path = sys.argv[1]
data = open(path, "rb").read()
if any(byte not in {0x0A} | set(range(0x20, 0x7F)) for byte in data):
    print("byte outside LF and printable ASCII")
    sys.exit(1)
text = data.decode("ascii")
comment = re.compile(r" #.*$")
canonical_re = re.compile(r"[ ]*(-[ ]+)?uses:[ ]*(.*)$")
canonical = [comment.sub("", match.group(2)) for line in text.split("\n") if (match := canonical_re.match(line))]


class Outside(ValueError):
    pass


try:
    events = list(yaml.parse(text, Loader=yaml.SafeLoader))
except yaml.YAMLError as error:
    print("YAML: " + str(error).splitlines()[0])
    sys.exit(1)
for event in events:
    if isinstance(event, yaml.AliasEvent) or getattr(event, "anchor", None) is not None or getattr(event, "tag", None) is not None:
        print("outside the subset: anchor, alias or tag")
        sys.exit(1)
events = iter(events)


def expect(kind):
    if not isinstance(next(events), kind):
        raise Outside("outside the subset: expected one document")


def node(event):
    if isinstance(event, yaml.ScalarEvent):
        return event.value
    if isinstance(event, yaml.SequenceStartEvent):
        while not isinstance(child := next(events), yaml.SequenceEndEvent):
            node(child)
        return None
    if isinstance(event, yaml.MappingStartEvent):
        while not isinstance(key := next(events), yaml.MappingEndEvent):
            if not isinstance(key, yaml.ScalarEvent):
                raise Outside("outside the subset: non-scalar key")
            value = node(next(events))
            if key.value == "uses":
                decoded.append(value if isinstance(value, str) else "")
        return None
    raise Outside("outside the subset: expected a node")


decoded = []
try:
    expect(yaml.StreamStartEvent)
    expect(yaml.DocumentStartEvent)
    node(next(events))
    expect(yaml.DocumentEndEvent)
    expect(yaml.StreamEndEvent)
except (Outside, StopIteration, RecursionError) as error:
    print(error if str(error) else "outside the subset")
    sys.exit(1)
if decoded != canonical:
    print("decoded uses does not match canonical lines: " + ", ".join(decoded))
    sys.exit(1)
PY
) || st=$?
  if [ "$st" -ne 0 ]; then
    printf 'check-pins: %s: %s\n' "$file" "$err" >&2
    return 1
  fi
}

scan_file() {
  local file=$1 line value n=0 status=0
  [ ! -L "$file" ] || { printf 'check-pins: symlink %s\n' "$file" >&2; return 1; }
  cross_check "$file" || status=1
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    if [[ $line =~ ^[[:space:]]*(-[[:space:]]+)?uses:[[:space:]]*(.*)$ ]]; then
      value=${BASH_REMATCH[2]}
      if is_local "$value" || is_pin "$value"; then
        continue
      fi
      printf 'check-pins: %s:%s: %s\n' "$file" "$n" "$value" >&2
      status=1
    elif odd_uses "$line"; then
      printf 'check-pins: %s:%s: %s\n' "$file" "$n" "$line" >&2
      status=1
    fi
  done <"$file"
  return "$status"
}

scan_tree() {
  local dir=$1 status=0 f had_dot=0 had_case=0
  shopt -q dotglob && had_dot=1
  shopt -q nocaseglob && had_case=1
  shopt -s dotglob nocaseglob
  local files=("$dir"/.github/workflows/*.yml "$dir"/.github/workflows/*.yaml \
    "$dir"/.github/actions/*/action.[Yy][Mm][Ll] \
    "$dir"/.github/actions/*/action.[Yy][Aa][Mm][Ll])
  [ "$had_dot" -eq 1 ] || shopt -u dotglob
  [ "$had_case" -eq 1 ] || shopt -u nocaseglob
  [ "${#files[@]}" -gt 0 ] || {
    printf 'check-pins: no workflow or composite action under %s\n' "$dir" >&2
    return 1
  }
  for f in "${files[@]}"; do
    scan_file "$f" || status=1
  done
  return "$status"
}

check_dependabot() {
  local file=$1/.github/dependabot.yml
  if [ ! -f "$file" ] || [ -L "$file" ]; then
    die "dependabot.yml is missing"
  fi
  grep -Eq '^[[:space:]]*(-[[:space:]]+)?package-ecosystem:[[:space:]]*"?github-actions"?[[:space:]]*$' "$file" \
    || die "dependabot.yml has no github-actions entry"
}

expect_fail() {
  local name=$1 body=$2 needle=$3 dir err st
  dir=$(mktemp -d)
  mkdir -p "$dir/.github/workflows"
  printf '%s\n' "$body" >"$dir/.github/workflows/t.yml"
  st=0
  err=$(scan_tree "$dir" 2>&1) || st=$?
  rm -rf "$dir"
  [ "$st" -eq 1 ] || die "self-test $name exited $st"
  printf '%s\n' "$err" | grep -qF -- "$needle" || die "self-test $name did not report $needle"
}

expect_fail_raw() {
  local name=$1 rel=$2 needle=$3 bytes=$4 dir err st
  dir=$(mktemp -d)
  mkdir -p "$dir/$(dirname "$rel")"
  printf '%b' "$bytes" >"$dir/$rel"
  st=0
  err=$(scan_tree "$dir" 2>&1) || st=$?
  rm -rf "$dir"
  [ "$st" -eq 1 ] || die "self-test $name exited $st: $err"
  printf '%s\n' "$err" | grep -qF -- "$needle" || die "self-test $name did not report $needle: $err"
}

expect_fail_named() {
  local name=$1 rel=$2 body=$3 needle=$4 dir err st
  dir=$(mktemp -d)
  mkdir -p "$dir/$(dirname "$rel")"
  printf '%s\n' "$body" >"$dir/$rel"
  st=0
  err=$(scan_tree "$dir" 2>&1) || st=$?
  rm -rf "$dir"
  [ "$st" -eq 1 ] || die "self-test $name exited $st: $err"
  printf '%s\n' "$err" | grep -qF -- "$needle" || die "self-test $name did not report $needle: $err"
}

expect_ok() {
  local name=$1 body=$2 dir err st
  dir=$(mktemp -d)
  mkdir -p "$dir/.github/workflows"
  printf '%s\n' "$body" >"$dir/.github/workflows/t.yml"
  st=0
  err=$(scan_tree "$dir" 2>&1) || st=$?
  rm -rf "$dir"
  [ "$st" -eq 0 ] || die "self-test $name exited $st: $err"
  [ -z "$err" ] || die "self-test $name printed $err"
}

self_test() {
  local sha=3d3c42e5aac5ba805825da76410c181273ba90b1
  local upper=3D3C42E5AAC5BA805825DA76410C181273BA90B1
  expect_fail tag '      - uses: actions/checkout@v4' '@v4'
  expect_fail short '      - uses: actions/checkout@3d3c42e' '@3d3c42e'
  expect_fail bare "      - uses: actions/checkout@${sha}" "@${sha}"
  expect_fail short_tag "      - uses: actions/checkout@${sha} # v7" '# v7'
  expect_fail two_part "      - uses: actions/checkout@${sha} # v7.0" '# v7.0'
  expect_fail four_part "      - uses: actions/checkout@${sha} # v7.0.1.0" 'v7.0.1.0'
  expect_fail capital_v "      - uses: actions/checkout@${sha} # V7.0.1" 'V7.0.1'
  expect_fail no_v "      - uses: actions/checkout@${sha} # 7.0.1" '# 7.0.1'
  expect_fail no_space "      - uses: actions/checkout@${sha} #v7.0.1" '#v7.0.1'
  expect_fail trail_space "      - uses: actions/checkout@${sha} # v7.0.1 " '# v7.0.1 '
  expect_fail github_case '      - uses: ./.GitHub/Actions/setup' './.GitHub/Actions/setup'
  expect_fail github_g '      - uses: ./.Github/actions/setup' './.Github/actions/setup'
  expect_fail github_a '      - uses: ./.github/Actions/setup' './.github/Actions/setup'
  expect_fail backslash ' - run: echo \
 - uses: actions/checkout@v4' 'actions/checkout@v4'
  expect_fail_raw no_newline '.github/workflows/t.yml' 'actions/checkout@v4' ' - uses: actions/checkout@v4'
  expect_fail comment_tail "      - uses: actions/checkout@${sha} # v7.0.1 extra" 'extra'
  expect_fail local_suffix '      - uses: actions/checkout@v4 # ./.github/actions/setup' 'checkout@v4 #'
  expect_fail pin_suffix "      - uses: actions/checkout@v4 # actions/checkout@${sha} # v7.0.1" 'checkout@v4 #'
  expect_fail hex39 "      - uses: actions/checkout@${sha%?} # v7.0.1" "@${sha%?} "
  expect_fail hex41 "      - uses: actions/checkout@${sha}a # v7.0.1" "@${sha}a "
  expect_fail hexg "      - uses: actions/checkout@${sha%?}g # v7.0.1" 'g # v7.0.1'
  expect_fail local_nested '      - uses: ./.github/actions/setup/extra' 'setup/extra'
  expect_fail space '      - uses : actions/checkout@v4' 'uses :'
  expect_fail dquote '      - "uses": actions/checkout@v4' '"uses":'
  expect_fail squote "      - 'uses': actions/checkout@v4" "'uses':"
  expect_fail explicit '        ? uses' '? uses'
  expect_fail flow '      - {name: cache, uses: actions/cache@v4}' '{name: cache, uses:'
  expect_fail dot_owner "      - uses: ./.github/actions/setup@${sha} # v7.0.1" './.github/actions/setup@'
  expect_fail owner_dotdot "      - uses: ../checkout@${sha} # v7.0.1" '../checkout@'
  expect_fail owner_dot "      - uses: .a/checkout@${sha} # v1.2.3" '.a/checkout@'
  expect_fail_named hidden '.github/workflows/.hidden.yml' '      - uses: actions/checkout@v4' '@v4'
  expect_fail_named upper_ext '.github/workflows/T.YML' '      - uses: actions/checkout@v4' '@v4'
  expect_fail_named composite '.github/actions/cache/action.yml' '      uses : actions/cache@v4' 'uses :'
  expect_fail upper "      - uses: actions/checkout@${upper} # v7.0.1" "@${upper}"
  expect_fail docker '      - uses: docker://alpine:3.8' 'docker://alpine:3.8'
  expect_fail quotes "      - uses: \"actions/checkout@${sha} # v7.0.1\"" "\"actions/checkout@"
  expect_fail quotes2 "      - uses: 'actions/checkout@${sha} # v7.0.1'" "'actions/checkout@"
  expect_fail branch '      - uses: actions/checkout@main' '@main'
  expect_fail major '      - uses: actions/checkout@v7.0.1' '@v7.0.1'
  expect_fail local_comment '      - uses: ./.github/actions/setup # local' '# local'
  expect_fail local_dot '      - uses: ./.github/actions/.' './.github/actions/.'
  expect_fail local_dotdot '      - uses: ./.github/actions/..' './.github/actions/..'
  expect_fail repo_dotdot "      - uses: actions/..@${sha} # v7.0.1" 'actions/..@'
  expect_fail path_dotdot "      - uses: actions/checkout/..@${sha} # v7.0.1" 'checkout/..@'
  expect_fail repo_dot "      - uses: actions/.@${sha} # v7.0.1" 'actions/.@'
  expect_fail path_dot "      - uses: actions/checkout/.@${sha} # v7.0.1" 'checkout/.@'
  expect_fail_named escape '.github/actions/setup/action.yml' 'runs:
  using: composite
  steps:
    - "\x75ses": actions/cache@v4' 'actions/cache@v4'
  expect_fail_named explicit_comment '.github/actions/setup/action.yml' 'runs:
  using: composite
  steps:
    - ? uses # restore
      : actions/cache@v4' 'actions/cache@v4'
  expect_fail_named uescape '.github/workflows/t.yml' '      - "\U00000075ses": actions/cache@v4' 'actions/cache@v4'
  expect_fail_named yml_escape '.github/workflows/T.YML' '      - "\x75ses": actions/cache@v4' 'actions/cache@v4'
  expect_fail flow_seq 'steps: [uses: actions/cache@v4]' 'actions/cache@v4'
  expect_fail flow_explicit '      - { ? uses : actions/cache@v4 }' 'actions/cache@v4'
  expect_fail anchor '      - &a uses: actions/cache@v4' 'anchor, alias or tag'
  expect_fail yaml_tag '      - !!str uses: actions/cache@v4' 'anchor, alias or tag'
  expect_fail tag_key '      - ? !!str uses
        : actions/cache@v4' 'anchor, alias or tag'
  expect_fail alias 'k: &id uses
steps:
  - ? *id
    : actions/cache@v4' 'anchor, alias or tag'
  expect_fail_raw cr_step '.github/actions/setup/action.yml' 'byte' 'runs:\n  using: composite\n  steps:\n    - name: Build\r\n      uses: actions/cache@v4\n'
  expect_fail_raw nel_step '.github/actions/setup/action.yml' 'byte' 'runs:\n  using: composite\n  steps:\n    - name: Build\xc2\x85      uses: actions/cache@v4\n'
  expect_fail_raw ls_break '.github/workflows/t.yml' 'byte' 'steps:\n  - name: Build\xe2\x80\xa8    uses: actions/cache@v4\n'
  expect_fail_raw ps_break '.github/workflows/t.yml' 'byte' 'steps:\n  - name: Build\xe2\x80\xa9    uses: actions/cache@v4\n'
  expect_fail_raw bom '.github/workflows/t.yml' 'byte' '\xef\xbb\xbfsteps:\n  - uses: actions/cache@v4\n'
  expect_fail_raw tab_indent '.github/workflows/t.yml' 'byte' 'steps:\n\t- uses: actions/cache@v4\n'
  expect_fail_raw cr_only '.github/workflows/t.yml' 'byte' '\r'
  expect_fail_named second_doc '.github/workflows/t.yml' 'steps:
 - uses: ./.github/actions/setup
---
- "\x75ses": actions/checkout@v4' 'expected one document'
  expect_fail_named sequence_key '.github/workflows/t.yml' 'steps:
  - ? [uses]
    : actions/checkout@v4' 'non-scalar key'
  expect_fail run_line '      - run: echo ok
        uses: actions/checkout@v4' '@v4'
  expect_ok local '      - uses: ./.github/actions/setup'
  expect_ok pin "      - uses: actions/checkout@${sha} # v7.0.1"
  expect_ok subpath '        uses: actions/cache/restore@55cc8345863c7cc4c66a329aec7e433d2d1c52a9 # v6.1.0'
  expect_ok run_text '      - run: "echo uses: actions/checkout@v4"
      - uses: ./.github/actions/setup'
  printf 'ok   self-test\n'
}

resolve_value() {
  local value=$1 attempt st out errfile sum refname peeled='' plain='' want=''
  if is_local "$value"; then
    return 0
  fi
  is_pin "$value" || die "not a pin: $value"
  local action=${value%%@*} sha=${value#*@} tag=${value##* }
  sha=${sha%% *}
  local owner=${action%%/*}
  local rest=${action#*/}
  local repo=${rest%%/*}
  local url="https://github.com/${owner}/${repo}"
  errfile=$(mktemp)
  st=1
  for attempt in 1 2 3; do
    st=0
    out=$(GIT_TERMINAL_PROMPT=0 timeout 20 git ls-remote --exit-code --tags "$url" \
      "refs/tags/${tag}" "refs/tags/${tag}^{}" 2>"$errfile") || st=$?
    if [ "$st" -eq 0 ] || [ "$st" -eq 2 ]; then
      break
    fi
    sleep "$attempt"
  done
  if [ "$st" -ne 0 ] && [ "$st" -ne 2 ]; then
    die "lookup of ${owner}/${repo} ${tag} failed: $(head -n 1 "$errfile")"
  fi
  rm -f "$errfile"
  while read -r sum refname; do
    [[ $sum =~ ^[0-9a-f]{40}$ ]] || continue
    case $refname in
      *"^{}") peeled=$sum ;;
      "refs/tags/${tag}") plain=$sum ;;
    esac
  done <<<"$out"
  want=${peeled:-$plain}
  [ -n "$want" ] || die "tag ${tag} has no commit on ${owner}/${repo}"
  [ "$want" = "$sha" ] || die "${owner}/${repo} ${tag} is ${want}, not ${sha}"
}

resolve_diff() {
  local base st=0 diff line value count=0
  [ -n "${BASE_REF:-}" ] || die "empty BASE_REF"
  [[ $BASE_REF =~ ^[A-Za-z0-9._/-]+$ && $BASE_REF != *..* && $BASE_REF != -* ]] \
    || die "BASE_REF is not a branch name"
  base=$(git merge-base "origin/${BASE_REF}" HEAD) || die "merge-base failed"
  diff=$(git diff -U0 --no-color --text "$base" HEAD -- .github/workflows .github/actions) || st=$?
  [ "$st" -le 1 ] || die "diff failed"
  while IFS= read -r line; do
    case $line in
      +++*) continue ;;
      +*)
        line=${line#+}
        if [[ $line =~ ^[[:space:]]*(-[[:space:]]+)?uses:[[:space:]]*(.*)$ ]]; then
          value=${BASH_REMATCH[2]}
          resolve_value "$value"
          if is_pin "$value"; then
            count=$((count + 1))
          fi
        elif odd_uses "$line"; then
          die "not a pin: $line"
        fi
        ;;
    esac
  done <<<"$diff"
  printf 'ok   resolved %s changed pins\n' "$count"
}

shopt -s nullglob

case ${1:-} in
  --self-test)
    self_test
    ;;
  --scan)
    [ $# -eq 2 ] || die "usage: check-pins.sh --scan DIR"
    scan_tree "$2"
    ;;
  --dependabot)
    [ $# -eq 2 ] || die "usage: check-pins.sh --dependabot DIR"
    check_dependabot "$2"
    ;;
  --resolve-value)
    [ $# -eq 2 ] || die "usage: check-pins.sh --resolve-value VALUE"
    resolve_value "$2"
    ;;
  "")
    cd "$root"
    self_test
    scan_tree "$root"
    printf 'ok   pinned actions\n'
    check_dependabot "$root"
    if [ "${EVENT_NAME:-}" = pull_request ]; then
      resolve_diff
    fi
    ;;
  *)
    die "usage: check-pins.sh [--self-test | --scan DIR | --dependabot DIR | --resolve-value VALUE]"
    ;;
esac
