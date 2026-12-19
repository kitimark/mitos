#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

script_dir=$(cd "$(dirname "$0")" && pwd)
workspaces=(. examples/acme eval/score eval/mutants eval/diff run)

die() {
  printf '%s\n' "$*" >&2
  exit 1
}

load_predicate() {
  local src def
  src=$script_dir/install-toolchains.sh
  [ -f "$src" ] || die "install-toolchains.sh is missing"
  def=$(awk '
    /^toolchain_files_to_install\(\) \{/ { capture = 1 }
    capture { print }
    capture && /^\}/ { exit }
  ' "$src")
  [ -n "$def" ] || die "toolchain_files_to_install is missing from install-toolchains.sh"
  eval "$def"
  declare -F toolchain_files_to_install >/dev/null \
    || die "toolchain_files_to_install did not load"
}

toml_body() {
  cat <<'AWK'
function body(line,    i, n, q, c, out) {
  n = length(line)
  q = 0
  out = ""
  for (i = 1; i <= n; i++) {
    c = substr(line, i, 1)
    if (c == "\"") q = !q
    else if (c == "#" && !q) break
    out = out c
  }
  sub(/[[:space:]]+$/, "", out)
  return out
}
AWK
}

lakefile_program() {
  { toml_body; cat <<'AWK'
function flush(    i, text, is_math, rev_at) {
  if (n == 0) return
  is_math = 0
  rev_at = 0
  for (i = 1; i <= n; i++) {
    text = body(row[i])
    if (text ~ /^name[[:space:]]*=[[:space:]]*"mathlib"[[:space:]]*$/) is_math = 1
    if (text ~ /^rev[[:space:]]*=[[:space:]]*"/) {
      if (rev_at != 0) rev_at = -1
      else rev_at = i
    }
  }
  if (in_req && is_math) {
    seen++
    if (rev_at <= 0) missing = 1
    else if (mode == "rewrite") {
      for (i = 1; i <= n; i++) {
        if (i == rev_at) {
          match(row[i], /^[[:space:]]*/)
          print substr(row[i], 1, RLENGTH) "rev = \"" ver "\""
          replaced++
        } else print row[i]
      }
    }
  } else if (mode == "rewrite") {
    for (i = 1; i <= n; i++) print row[i]
  }
  n = 0
  in_req = 0
}
/^\[\[/ {
  flush()
  in_req = (body($0) == "[[require]]")
  if (mode == "rewrite") print
  next
}
{
  n++
  row[n] = $0
}
END {
  flush()
  if (seen > 1 || missing) exit 2
  if (mode == "state") {
    if (seen == 1) print "required"
    else print "absent"
  } else if (seen != 1 || replaced != 1) exit 2
}
AWK
  }
}

# The other git requires of core/lakefile.toml that follow Lean's release tags: a [[require]] with
# one `git = "<url>"`, one `rev = "<ver>"` and a name other than mathlib. CSLib is one (#1194): its
# tag must move with Mathlib's, or `check_packages` finds it still on the old toolchain.
# mode=list prints `<name>\t<url>` for each one; mode=rewrite sets its rev to `new`.
followers_program() {
  { toml_body; cat <<'AWK'
function flush(    i, text, name, url, revs, gits, rev_at, v) {
  if (n == 0) return
  name = ""; url = ""; revs = 0; gits = 0; rev_at = 0
  for (i = 1; i <= n; i++) {
    text = body(row[i])
    if (text ~ /^name[[:space:]]*=[[:space:]]*"[^"]*"$/) {
      name = text
      sub(/^name[[:space:]]*=[[:space:]]*"/, "", name)
      sub(/"$/, "", name)
    }
    if (text ~ /^git[[:space:]]*=[[:space:]]*"[^"]*"$/) {
      gits++
      url = text
      sub(/^git[[:space:]]*=[[:space:]]*"/, "", url)
      sub(/"$/, "", url)
    }
    if (text ~ /^rev[[:space:]]*=/) {
      revs++
      v = text
      if (v ~ /^rev[[:space:]]*=[[:space:]]*"[^"]*"$/) {
        sub(/^rev[[:space:]]*=[[:space:]]*"/, "", v)
        sub(/"$/, "", v)
        if (v == ver) rev_at = i
      }
    }
  }
  follow = in_req && name != "" && name != "mathlib" && gits == 1 && revs == 1 && rev_at > 0
  if (mode == "list" && follow) print name "\t" url
  if (mode == "rewrite") {
    for (i = 1; i <= n; i++) {
      if (follow && i == rev_at) {
        match(row[i], /^[[:space:]]*/)
        print substr(row[i], 1, RLENGTH) "rev = \"" new "\""
      } else print row[i]
    }
  }
  n = 0
  in_req = 0
}
/^\[\[/ {
  flush()
  in_req = (body($0) == "[[require]]")
  if (mode == "rewrite") print
  next
}
{
  n++
  row[n] = $0
}
END { flush() }
AWK
  }
}

# The followers pinned at tag $1, one `<name>\t<url>` per line.
followers() {
  local src=core/lakefile.toml
  version_ok "$1" || return 0
  followers_program | awk -v mode=list -v ver="$1" -f - "$src"
}

set_follower_revs() {
  local from=$1 to=$2 src=core/lakefile.toml tmp status
  tmp=$(mktemp "$src.XXXXXX")
  set +e
  followers_program | awk -v mode=rewrite -v ver="$from" -v new="$to" -f - "$src" >"$tmp"
  status=$?
  set -e
  if [ "$status" -ne 0 ]; then
    rm -f "$tmp"
    die "core/lakefile.toml follower revs cannot be set"
  fi
  mv "$tmp" "$src"
}

pinned_version() {
  local tc
  if [ -L lean-toolchain ] || [ ! -f lean-toolchain ]; then
    die "lean-toolchain is missing"
  fi
  tc=$(tr -d '\r' <lean-toolchain)
  printf '%s\n' "${tc#leanprover/lean4:}"
}

mathlib_state() {
  local src=core/lakefile.toml
  if [ ! -e "$src" ]; then
    printf 'absent\n'
    return 0
  fi
  if [ -L "$src" ] || [ ! -f "$src" ]; then
    printf 'core/lakefile.toml is not a regular file\n' >&2
    return 1
  fi
  lakefile_program | awk -v mode=state -f - "$src"
}

version_ok() {
  [[ $1 =~ ^v[0-9]+\.[0-9]+\.[0-9]+(-rc[0-9]+)?$ ]]
}

tag_present() {
  local version=$1 name=${2:-mathlib} url=${3:-https://github.com/leanprover-community/mathlib4}
  local listing ref
  ref=refs/tags/$version
  printf '%s tag check: %s %s\n' "$name" "$url" "$ref"
  if ! listing=$(GIT_TERMINAL_PROMPT=0 git ls-remote --tags "$url" "$ref"); then
    die "git ls-remote failed for $url $ref"
  fi
  printf '%s\n' "$listing"
  printf '%s\n' "$listing" | awk -v ref="$ref" '
    BEGIN { found = 0 }
    {
      n = split($0, a, "\t")
      if (n == 2 && a[1] ~ /^[0-9a-fA-F]+$/ && (a[2] == ref || a[2] == ref "^{}")) found = 1
    }
    END { exit found ? 0 : 1 }
  '
}

write_toolchains() {
  local version=$1 n=0 f
  while IFS= read -r -d '' f; do
    if [ -L "$f" ] || [ ! -f "$f" ]; then
      die "refusing to write $f"
    fi
    printf 'leanprover/lean4:%s\n' "$version" >"$f"
    n=$((n + 1))
  done < <(toolchain_files_to_install)
  [ "$n" -gt 0 ] || die "no lean-toolchain file found"
}

set_mathlib_rev() {
  local version=$1 src=core/lakefile.toml tmp status
  tmp=$(mktemp "$src.XXXXXX")
  set +e
  lakefile_program | awk -v mode=rewrite -v ver="$version" -f - "$src" >"$tmp"
  status=$?
  set -e
  if [ "$status" -ne 0 ]; then
    rm -f "$tmp"
    die "core/lakefile.toml mathlib rev cannot be set"
  fi
  mv "$tmp" "$src"
}

phase_bump() {
  local version=$1 state status=0 pinned="" list name url
  version_ok "$version" || die "bad version: $version"
  load_predicate
  state=$(mathlib_state) || die "core/lakefile.toml mathlib require cannot be read"
  case $state in
    absent) ;;
    required)
      if ! tag_present "$version"; then
        printf 'mathlib has no tag %s yet\n' "$version"
        exit 3
      fi
      pinned=$(pinned_version)
      list=$(followers "$pinned") || die "core/lakefile.toml requires cannot be read"
      while IFS=$'\t' read -r name url; do
        [ -n "$name" ] || continue
        if ! tag_present "$version" "$name" "$url"; then
          printf '%s has no tag %s yet\n' "$name" "$version"
          exit 3
        fi
      done <<<"$list"
      ;;
    *) die "core/lakefile.toml mathlib state is $state" ;;
  esac
  if [ "$state" = required ]; then
    set +e
    lakefile_program | awk -v mode=rewrite -v ver="$version" -f - core/lakefile.toml >/dev/null
    status=$?
    set -e
    [ "$status" -eq 0 ] || die "core/lakefile.toml mathlib rev cannot be set"
  fi
  write_toolchains "$version"
  if [ "$state" = required ]; then
    set_mathlib_rev "$version"
    if version_ok "$pinned" && [ "$pinned" != "$version" ]; then
      set_follower_revs "$pinned" "$version"
    fi
  fi
}

lake_update() {
  local dir=$1
  shift
  if [ -L "$dir" ] || [ ! -d "$dir" ]; then
    die "missing workspace $dir"
  fi
  printf 'update %s: lake %s\n' "$dir" "$*"
  ( cd "$dir" && MATHLIB_NO_CACHE_ON_UPDATE=1 lake "$@" )
}

git_entries() {
  jq -e -S -c '
    if (.packages | type) != "array" then
      error("packages is not an array")
    else
      [ .packages[]
        | select(.type == "git")
        | del(.inherited)
      ]
      | if any(.[]; (.name | type) != "string" or (.url | type) != "string"
            or (.rev | type) != "string" or (.inputRev | type) != "string") then
          error("git entry missing a field")
        else
          sort_by(.name, .url, .rev, .inputRev)
        end
    end
  ' "$1"
}

# Since #1200, mitos-diff depends only on Lean and has its own packages directory.
# Check the committed manifest and Lake's output, even if a leaked pin matches core.
check_diff_manifest() {
  local f=eval/diff/lake-manifest.json
  if [ -L "$f" ] || [ ! -f "$f" ]; then
    die "$f is missing"
  fi
  jq -se 'length == 1 and .[0].packages == [] and .[0].packagesDir == ".lake/packages"' "$f" >/dev/null \
    || die "$f must list no packages and use .lake/packages"
}

check_manifests() {
  local core_entries got bad=0 ws f
  core_entries=$(git_entries core/lake-manifest.json) \
    || die "core/lake-manifest.json git entries are unreadable"
  for ws in "${workspaces[@]}"; do
    if [ "$ws" = eval/diff ]; then
      check_diff_manifest
      continue
    fi
    f=$ws/lake-manifest.json
    if [ -L "$f" ] || [ ! -f "$f" ]; then
      die "$f is missing"
    fi
    got=$(git_entries "$f") || die "$f git entries are unreadable"
    if [ "$got" != "$core_entries" ]; then
      printf '%s git entries differ from core/lake-manifest.json\n' "$f" >&2
      bad=1
    fi
  done
  [ "$bad" -eq 0 ] || exit 1
}

git_require_names() {
  { toml_body; cat <<'AWK'
function flush() {
  if (in_req && path == "" && name != "") print name
  in_req = 0
  name = ""
  path = ""
}
/^\[\[/ {
  flush()
  in_req = (body($0) == "[[require]]")
  next
}
in_req {
  text = body($0)
  if (text ~ /^name[[:space:]]*=[[:space:]]*"/) {
    name = text
    sub(/^name[[:space:]]*=[[:space:]]*"/, "", name)
    sub(/".*$/, "", name)
  }
  if (text ~ /^path[[:space:]]*=/) path = 1
}
END { flush() }
AWK
  } | awk -f - "$1"
}

check_packages() {
  local candidate file ws pkg tc got
  if [ -L lean-toolchain ] || [ ! -f lean-toolchain ]; then
    die "lean-toolchain is missing"
  fi
  candidate=$(tr -d '\r' <lean-toolchain)
  version_ok "${candidate#leanprover/lean4:}" \
    || die "lean-toolchain is not a candidate pin"
  candidate=leanprover/lean4:${candidate#leanprover/lean4:}
  for ws in core "${workspaces[@]}"; do
    file=$ws/lakefile.toml
    if [ -L "$file" ] || [ ! -f "$file" ]; then
      die "$file is missing"
    fi
    while IFS= read -r pkg; do
      [ -n "$pkg" ] || continue
      case $pkg in
        *[!A-Za-z0-9._-]*) die "bad package name $pkg" ;;
      esac
      tc=$ws/.lake/packages/$pkg/lean-toolchain
      if [ ! -f "$tc" ] || [ -L "$tc" ]; then
        printf '%s: lean-toolchain missing\n' "$pkg" >&2
        exit 1
      fi
      got=$(tr -d '\r' <"$tc")
      if [ "$got" != "$candidate" ]; then
        printf '%s: lean-toolchain is %s, candidate is %s\n' "$pkg" "$got" "$candidate" >&2
        exit 1
      fi
    done < <(git_require_names "$file")
  done
}

check_lock() {
  local status=0 out n
  set +e
  out=$(lake exe mitos-gate lock --check 2>&1)
  status=$?
  set -e
  printf '%s\n' "$out"
  if [ "$status" -eq 0 ]; then
    printf 'lock: unchanged\n'
    return 0
  fi
  n=$(printf '%s\n' "$out" | grep -cE '^[+-] ' || true)
  printf 'lock: %s lines change (review the lock diff)\n' "$n"
  return 1
}

phase_lock() {
  local state had=0 ws list name url
  local -a pkgs=(mathlib)
  state=$(mathlib_state) || die "core/lakefile.toml mathlib require cannot be read"
  case $state in
    required) ;;
    absent) return 0 ;;
    *) die "core/lakefile.toml mathlib state is $state" ;;
  esac
  command -v jq >/dev/null 2>&1 || die "jq is not installed"
  check_diff_manifest
  if [ -e core/lean-toolchain ] || [ -L core/lean-toolchain ]; then
    had=1
  fi
  list=$(pinned_version) || exit 1
  list=$(followers "$list") || die "core/lakefile.toml requires cannot be read"
  while IFS=$'\t' read -r name url; do
    [ -n "$name" ] || continue
    case $name in
      *[!A-Za-z0-9._-]*) die "bad package name $name" ;;
    esac
    pkgs+=("$name")
  done <<<"$list"
  lake_update core update "${pkgs[@]}"
  for ws in "${workspaces[@]}"; do
    lake_update "$ws" update
  done
  if [ "$had" -eq 0 ] && [ -e core/lean-toolchain ]; then
    if [ -L core/lean-toolchain ] || [ ! -f core/lean-toolchain ]; then
      die "core/lean-toolchain is not a regular file"
    fi
    rm -f core/lean-toolchain
  fi
  check_manifests
  check_packages
  check_lock
}

case ${1:-} in
  --lock)
    [ "$#" -eq 1 ] || die "usage: bump-lean.sh --lock"
    phase_lock
    ;;
  *)
    [ "$#" -eq 1 ] || die "usage: bump-lean.sh <version>"
    phase_bump "$1"
    ;;
esac
