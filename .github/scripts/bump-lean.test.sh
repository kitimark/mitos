#!/usr/bin/env bash
# bump-lean.test.sh               the cases that need no build, in the rules job on every run
# bump-lean.test.sh --planner     every other case, on the built gate's planner, about 40 s
# With --if-changed, a pull request that changes no file these cases read skips them. Every other run
# takes them, so the daily run on main does.
set -euo pipefail
export LC_ALL=C

root=$(cd "$(dirname "$0")/../.." && pwd)
script=$root/.github/scripts/bump-lean.sh
version=v4.36.0-rc2
candidate=leanprover/lean4:$version
old=leanprover/lean4:v4.35.0
rev_old=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
rev_bad=bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb

command -v jq >/dev/null 2>&1 || { printf 'FAIL jq is not installed\n' >&2; exit 1; }
[ -x "$script" ] || { printf 'FAIL %s is not executable\n' "$script" >&2; exit 1; }

pass=0
fail=0

git_package() {
  local rev=$1 inherited=$2
  printf '{"url":"https://github.com/leanprover-community/mathlib4","type":"git","subDir":null,"scope":"","rev":"%s","name":"mathlib","inputRev":"v4.35.0","inherited":%s,"configFile":"lakefile.lean"}' \
    "$rev" "$inherited"
}

write_manifest() {
  local path=$1 rev=$2 inherited=$3 packages_dir=$4 extra=$5
  mkdir -p "$(dirname "$path")"
  if [ -n "$extra" ]; then
    printf '{"version":"1.3.0","packagesDir":"%s","packages":[%s,%s],"name":"fixture"}\n' \
      "$packages_dir" "$extra" "$(git_package "$rev" "$inherited")" >"$path"
  else
    printf '{"version":"1.3.0","packagesDir":"%s","packages":[%s],"name":"fixture"}\n' \
      "$packages_dir" "$(git_package "$rev" "$inherited")" >"$path"
  fi
}

seed() {
  local fx=$1 mathlib=$2 acme_rev=$3
  local ws
  for ws in . examples/acme eval/score eval/mutants eval/diff run cli/proofs eval/extra eval/yaml-oracle .lake/packages/decoy core/.lake/packages/mathlib; do
    mkdir -p "$fx/$ws"
  done
  printf '%s\n' "$old" >"$fx/lean-toolchain"
  for ws in examples/acme eval/score eval/mutants eval/diff run cli/proofs eval/extra; do
    printf '%s\n' "$old" >"$fx/$ws/lean-toolchain"
  done
  printf '%s\n' 'leanprover/lean4:v4.32.0' >"$fx/eval/yaml-oracle/lean-toolchain"
  printf '%s\n' 'leanprover/lean4:v4.0.0' >"$fx/.lake/packages/decoy/lean-toolchain"
  printf '%s\n' "$old" >"$fx/core/.lake/packages/mathlib/lean-toolchain"
  if [ "$mathlib" = yes ]; then
    cat >"$fx/core/lakefile.toml" <<'EOF'
name = "mitos-core"

[[require]]
name = "other"
path = "../other"
rev = "keep-me"

[[require]] # mathlib
git = "https://github.com/leanprover-community/mathlib4"
rev = "v4.35.0" # pin
name = "mathlib" # proof dependency

[[require]]
name = "after"
path = "../after"
rev = "leave-me"
EOF
  else
    printf 'name = "mitos-core"\n' >"$fx/core/lakefile.toml"
  fi
  cat >"$fx/lakefile.toml" <<'EOF'
name = "mitos"

[[require]]
name = "mitos-core"
path = "core"
EOF
  for ws in examples/acme eval/score eval/mutants cli/proofs; do
    cat >"$fx/$ws/lakefile.toml" <<'EOF'
name = "workspace"

[[require]]
name = "mitos-core"
path = "../../core"
EOF
  done
  cat >"$fx/run/lakefile.toml" <<'EOF'
name = "mitos-run"

[[require]]
name = "mitos-core"
path = "../core"
EOF
  write_manifest "$fx/run/lake-manifest.json" "$rev_old" true "../core/.lake/packages" \
    '{"type":"path","name":"mitos-core","dir":"../core"}'
  write_manifest "$fx/core/lake-manifest.json" "$rev_old" false ".lake/packages" ""
  write_manifest "$fx/lake-manifest.json" "$rev_old" true "core/.lake/packages" \
    '{"type":"path","name":"mitos-core","dir":"core"}'
  write_manifest "$fx/examples/acme/lake-manifest.json" "$acme_rev" true "../../core/.lake/packages" \
    '{"type":"path","name":"mitos-core","dir":"../../core"}'
  write_manifest "$fx/eval/score/lake-manifest.json" "$rev_old" true "../../core/.lake/packages" \
    '{"type":"path","name":"acme","dir":"../../examples/acme"}'
  write_manifest "$fx/eval/mutants/lake-manifest.json" "$rev_old" true "../../core/.lake/packages" \
    '{"type":"path","name":"mitos","dir":"../.."}'
  write_manifest "$fx/cli/proofs/lake-manifest.json" "$rev_old" true "../../core/.lake/packages" \
    '{"type":"path","name":"mitos-cli","dir":".."}'
  printf 'name = "mitos-diff"\n' >"$fx/eval/diff/lakefile.toml"
  printf '%s\n' '{"version":"1.3.0","packagesDir":".lake/packages","packages":[],"name":"«mitos-diff»"}' \
    >"$fx/eval/diff/lake-manifest.json"
}

install_stubs() {
  local stubs=$1 mode=$2 present=$3
  cat >"$stubs/git" <<EOF
#!/usr/bin/env bash
printf '%s\\n' "\$*" >> "\$GIT_LOG"
if [ "\$1" = ls-remote ] && [ "\$2" = --tags ]; then
  if [ "\$GIT_TAG_PRESENT" = 1 ] && [ "\$3" != "\${GIT_TAG_ABSENT_URL-}" ]; then
    printf '0123456789abcdef0123456789abcdef01234567\\t%s\\n' "\$4"
  fi
  exit 0
fi
printf 'stub git: unexpected %s\\n' "\$*" >&2
exit 99
EOF
  cat >"$stubs/lake" <<EOF
#!/usr/bin/env bash
printf '%s\\t%s\\t%s\\n' "\$PWD" "\${MATHLIB_NO_CACHE_ON_UPDATE-}" "\$*" >> "\$LAKE_LOG"
if [ "\$1" = update ]; then
  if [ "$mode" = failed ]; then exit 9; fi
  if [ "$mode" != leave ]; then
    jq --arg ver "$version" '
      (.packages[] | select(.name == "mathlib" or .name == "cslib")) |=
      (.inputRev = \$ver | .rev = "0123456789abcdef0123456789abcdef01234567")
    ' lake-manifest.json >out && mv out lake-manifest.json || exit 1
    case $mode in
      moved) sed -i "s/0123456789abcdef0123456789abcdef01234567/$rev_bad/g" lake-manifest.json ;;
      duplicate) jq '.packages += [.packages[] | select(.name == "mathlib")]' lake-manifest.json >out && mv out lake-manifest.json ;;
    esac
  fi
fi
if [ "\$1" = update ] && [ "\${2:-}" = mathlib ]; then
  case $mode in
    agree|stale|drift|lockfail|moved|duplicate)
      printf '%s\\n' "$candidate" > lean-toolchain
      for p in "\${@:2}"; do
        if [[ $mode == stale && \$p == cslib ]]; then continue; fi
        mkdir -p ".lake/packages/\$p"
        printf '%s\\n' "$candidate" > ".lake/packages/\$p/lean-toolchain"
      done
      ;;
    mismatch)
      printf '%s\\n' "$candidate" > lean-toolchain
      mkdir -p .lake/packages/mathlib
      printf '%s\\n' 'leanprover/lean4:v4.0.0' > .lake/packages/mathlib/lean-toolchain
      ;;
  esac
  exit 0
fi
if [ "\$1" = update ] && [ "\$#" -eq 1 ]; then
  if [ -f next-manifest ]; then cp next-manifest lake-manifest.json; fi
  if [[ $mode == drift && -d core ]]; then echo "$old" >lean-toolchain; fi
  exit 0
fi
if [ "\$1" = exe ] && [ "\$2" = mitos-gate ] && [ "\$3" = manifests ]; then
  if [ "$mode" = lockfail ]; then echo '- Some.Import'; exit 1; fi
  printf '%s\\n' "every manifest holds core pins"
  exit 0
fi
printf 'stub lake: unexpected %s\\n' "\$*" >&2
exit 99
EOF
  chmod +x "$stubs/git" "$stubs/lake"
  export GIT_TAG_PRESENT=$present
  export GIT_TAG_ABSENT_URL=
}

snapshot() {
  local dir=$1 out=$2
  ( cd "$dir" && find . -print | sort | while IFS= read -r p; do
      if [ -f "$p" ]; then
        printf '%s %s\n' "$(sha256sum "$p")" "$p"
      else
        printf 'dir %s\n' "$p"
      fi
    done ) >"$out"
}

run_bump() {
  local fx=$1 stubs=$2
  shift 2
  if [[ ${full_bootstrap:-} == yes ]]; then
    ( cd "$fx" && PATH="$stubs:$PATH" "$script" "$@" )
  else
    # Replay the same CLI from the compiled gate module for the remaining fixtures.
    # Calling Lean's binary directly keeps elan from shadowing the stub Lake.
    ( cd "$fx"
      "$root/.github/scripts/install-toolchains.sh" --list >"$stubs/paths"
      mapfile -d '' -t paths <"$stubs/paths"
      PATH="$stubs:$PATH" ELAN_TOOLCHAIN="$(cat "$root/lean-toolchain")" LEAN_PATH="$lib" "$prefix/bin/lean" \
        --load-dynlib="$prefix/lib/lean/libLake_shared.so" --run "$stubs/Main.lean" \
        "$@" "$stubs/inventory" "${paths[@]}" )
  fi
}

prepare() {
  local mathlib=$1 acme_rev=$2 mode=$3 present=$4
  fx=$(mktemp -d)
  stubs=$(mktemp -d)
  trap 'rm -rf "$fx" "$stubs"' EXIT
  export LAKE_LOG=$stubs/lake.log GIT_LOG=$stubs/git.log
  : >"$LAKE_LOG"
  : >"$GIT_LOG"
  printf '%s\n' 'import MitosGate.Upgrade' 'def main := MitosGate.Upgrade.cli' >"$stubs/Main.lean"
  seed "$fx" "$mathlib" "$acme_rev"
  install_stubs "$stubs" "$mode" "$present"
}

assert_toolchains() {
  local fx=$1 ws
  for ws in lean-toolchain examples/acme/lean-toolchain eval/score/lean-toolchain \
      eval/mutants/lean-toolchain eval/diff/lean-toolchain run/lean-toolchain cli/proofs/lean-toolchain eval/extra/lean-toolchain \
      eval/yaml-oracle/lean-toolchain; do
    [ "$(cat "$fx/$ws")" = "$candidate" ] || { printf 'toolchain not rewritten: %s\n' "$ws" >&2; return 1; }
  done
  [ "$(cat "$fx/.lake/packages/decoy/lean-toolchain")" = 'leanprover/lean4:v4.0.0' ]
}

assert_update_order() {
  local log=$1 fx=$2
  awk -F '\t' '
    $3 ~ /^update/ {
      if ($2 != "1") bad = 1
      print $1 " " $3
    }
    END { exit bad ? 1 : 0 }
  ' "$log" >"$log.order"
  printf '%s\n' \
    "$fx/core update mathlib" \
    "$fx update" \
    "$fx/examples/acme update" \
    "$fx/eval/score update" \
    "$fx/eval/mutants update" \
    "$fx/eval/diff update" \
    "$fx/run update" \
    "$fx/cli/proofs update" >"$log.want"
  cmp -s "$log.want" "$log.order"
}

case_all_workspaces() {
  local file
  prepare yes "$rev_old" agree 1
  # Exercise the checkout's actual dependency layout through both bootstrap steps.
  full_bootstrap=yes
  export GITHUB_ENV=$stubs/workflow-env
  git -C "$root" ls-files '*lake-manifest.json' >"$stubs/tracked"
  while IFS= read -r file; do
    cp "$root/$file" "$fx/$file"
  done <"$stubs/tracked"
  run_bump "$fx" "$stubs" "$version" >/dev/null
  run_bump "$fx" "$stubs" --lock >/dev/null
  awk -F '\t' -v root="$fx" '
    $3 ~ /^update( |$)/ {
      dir = substr($1, length(root) + 1)
      print (dir == "" ? "" : substr(dir, 2) "/") "lake-manifest.json"
    }
  ' "$LAKE_LOG" | sort >"$stubs/updated"
  diff -u "$stubs/tracked" "$stubs/updated"
}

case_tag_exists() {
  local out code
  prepare yes "$rev_old" agree 1
  set +e
  out=$(run_bump "$fx" "$stubs" "$version" 2>&1)
  code=$?
  set -e
  [ "$code" -eq 0 ] || { printf '%s\n' "$out" >&2; return 1; }
  assert_toolchains "$fx"
  grep -q 'rev = "v4.36.0-rc2"' "$fx/core/lakefile.toml"
  grep -qxF '[[require]] # mathlib' "$fx/core/lakefile.toml"
  grep -q 'name = "mathlib" # proof dependency' "$fx/core/lakefile.toml"
  grep -q 'rev = "keep-me"' "$fx/core/lakefile.toml"
  grep -q 'rev = "leave-me"' "$fx/core/lakefile.toml"
  if grep -q 'rev = "v4.35.0"' "$fx/core/lakefile.toml"; then
    return 1
  fi
  [ ! -s "$LAKE_LOG" ]
  set +e
  out=$(run_bump "$fx" "$stubs" --lock 2>&1)
  code=$?
  set -e
  [ "$code" -eq 0 ] || { printf '%s\n' "$out" >&2; return 1; }
  assert_update_order "$LAKE_LOG" "$fx"
  grep -qx 'update core: lake update mathlib' <<<"$out"
  grep -qx 'lock: the manifests agree' <<<"$out"
  [ ! -e "$fx/core/lean-toolchain" ]
  [ "$(cat "$fx/core/.lake/packages/mathlib/lean-toolchain")" = "$candidate" ]
  grep -E 'exe mitos-gate manifests$' "$LAKE_LOG" >/dev/null
}

case_tag_missing() {
  local out code before after
  prepare yes "$rev_old" leave 0
  before=$stubs/before
  after=$stubs/after
  snapshot "$fx" "$before"
  set +e
  out=$(run_bump "$fx" "$stubs" "$version" 2>&1)
  code=$?
  set -e
  snapshot "$fx" "$after"
  [ "$code" -eq 3 ] || { printf 'exit %s\n%s\n' "$code" "$out" >&2; return 1; }
  grep -qx "mathlib has no tag $version yet" <<<"$out"
  cmp -s "$before" "$after"
  [ ! -s "$LAKE_LOG" ]
}

case_no_mathlib() {
  local out code before_lake
  prepare no "$rev_bad" leave 1
  cp "$fx/core/lakefile.toml" "$stubs/lakefile"
  set +e
  out=$(run_bump "$fx" "$stubs" "$version" 2>&1)
  code=$?
  set -e
  [ "$code" -eq 0 ] || { printf '%s\n' "$out" >&2; return 1; }
  assert_toolchains "$fx"
  cmp -s "$stubs/lakefile" "$fx/core/lakefile.toml"
  [ ! -s "$GIT_LOG" ]
  [ ! -s "$LAKE_LOG" ]
  before_lake=$stubs/manifests
  snapshot "$fx" "$before_lake"
  set +e
  out=$(run_bump "$fx" "$stubs" --lock 2>&1)
  code=$?
  set -e
  [ "$code" -eq 0 ] || { printf '%s\n' "$out" >&2; return 1; }
  [ ! -s "$LAKE_LOG" ]
  snapshot "$fx" "$stubs/after-lock"
  cmp -s "$before_lake" "$stubs/after-lock"
  ! grep -q 'git entries differ' <<<"$out"
}

case_manifest_disagrees() {
  local manifest=$1/lake-manifest.json out code
  prepare yes "$rev_old" leave 1
  if [ "${2:-}" = empty ]; then
    cp "$fx/eval/diff/lake-manifest.json" "$fx/$1/next-manifest"
  else
    sed -i "s/$rev_old/$rev_bad/g" "$fx/$manifest"
  fi
  set +e
  out=$( { run_bump "$fx" "$stubs" "$version" && run_bump "$fx" "$stubs" --lock; } 2>&1 )
  code=$?
  set -e
  [ "$code" -eq 1 ] || { printf 'exit %s\n%s\n' "$code" "$out" >&2; return 1; }
  grep -Fxq "$manifest git entries differ from core/lake-manifest.json" <<<"$out"
  ! grep $'\t'"exe " "$LAKE_LOG" >/dev/null
}

case_diff_manifest() {
  local file=$1 change=$2 dir out code=0
  prepare yes "$rev_old" agree 1
  dir=$fx/eval/diff
  case "$change" in
    git) cp "$fx/core/lake-manifest.json" "$dir/$file" ;;
    path) jq '.packages = [{"type":"path","name":"acme","dir":"../../examples/acme"}]' \
            "$dir/lake-manifest.json" >"$dir/$file" ;;
    shared) jq '.packagesDir = "../../core/.lake/packages"' "$dir/lake-manifest.json" >"$dir/$file" ;;
    malformed) printf '{broken' >"$dir/$file" ;;
    extra) cat "$dir/lake-manifest.json" "$dir/lake-manifest.json" >"$dir/$file" ;;
    *) return 1 ;;
  esac
  run_bump "$fx" "$stubs" "$version" >/dev/null
  out=$(run_bump "$fx" "$stubs" --lock 2>&1) || code=$?
  [ "$code" -eq 1 ]
  grep -Fxq 'eval/diff/lake-manifest.json must list no packages and use .lake/packages' <<<"$out"
  if [ "$file" = lake-manifest.json ]; then
    [ ! -s "$LAKE_LOG" ]
  else
    grep -qF "$dir"$'\t1\tupdate' "$LAKE_LOG"
  fi
  ! grep -q $'\t'"exe " "$LAKE_LOG"
}

case_phase1_never_calls_lake() {
  local out code
  prepare yes "$rev_old" agree 1
  set +e
  out=$(run_bump "$fx" "$stubs" "$version" 2>&1)
  code=$?
  set -e
  [ "$code" -eq 0 ] || { printf '%s\n' "$out" >&2; return 1; }
  [ ! -s "$LAKE_LOG" ]
  grep -q 'ls-remote --tags' "$GIT_LOG"
  assert_toolchains "$fx"
}

case_predicate_selects_yaml_oracle() {
  local out code
  prepare yes "$rev_old" leave 1
  set +e
  out=$(run_bump "$fx" "$stubs" "$version" 2>&1)
  code=$?
  set -e
  [ "$code" -eq 0 ] || { printf '%s\n' "$out" >&2; return 1; }
  [ "$(cat "$fx/eval/yaml-oracle/lean-toolchain")" = "$candidate" ]
  [ "$(cat "$fx/.lake/packages/decoy/lean-toolchain")" = 'leanprover/lean4:v4.0.0' ]
  [ "$(cat "$fx/eval/extra/lean-toolchain")" = "$candidate" ]
}

case_package_mismatch() {
  local out code
  assert_mismatch() {
    : >"$LAKE_LOG"
    rm -f "$fx/.lake/mitos-upgrade.json"
    set +e
    out=$( { run_bump "$fx" "$stubs" "$version" && run_bump "$fx" "$stubs" --lock; } 2>&1 )
    code=$?
    set -e
    [ "$code" -eq 1 ] || { printf 'exit %s\n%s\n' "$code" "$out" >&2; return 1; }
    # Leave 1 MiB after the diagnostic so a piped writer would still be writing when grep -q exits.
    printf -v out '%s\n%1048576s' "$out" ''
    grep -q '^mathlib: lean-toolchain is leanprover/lean4:v4.0.0, candidate is leanprover/lean4:v4.36.0-rc2$' <<<"$out"
    if grep $'\t'"exe " "$LAKE_LOG" >/dev/null; then
      return 1
    fi
  }
  prepare yes "$rev_old" mismatch 1
  assert_mismatch
  cat >"$fx/core/lakefile.toml" <<'EOF'
name = "mitos-core"

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.35.0"
EOF
  assert_mismatch
  cat >"$fx/core/lakefile.toml" <<'EOF'
name = "mitos-core"

[[require]]
name = "mathlib"
git.url = "https://github.com/leanprover-community/mathlib4"
rev = "v4.35.0"
EOF
  assert_mismatch
}

# Adds the libraries next to mathlib in core/lakefile.toml: cslib follows the toolchain's tag,
# `stays` is a git pin on an older tag and `branch` tracks a branch, so neither of those follows.
add_followers() {
  local fx=$1 ws
  for ws in core . examples/acme eval/score eval/mutants run cli/proofs; do
    jq --arg rev "$rev_old" '.packages += [
      {name:"cslib", type:"git", inherited:false, url:"https://github.com/leanprover/cslib", rev:$rev, inputRev:"v4.35.0"},
      {name:"stays", type:"git", inherited:false, url:"https://example.invalid/stays", rev:$rev, inputRev:"v4.34.0"},
      {name:"branch", type:"git", inherited:false, url:"https://example.invalid/branch", rev:$rev, inputRev:"main"}
    ]' "$fx/$ws/lake-manifest.json" >"$stubs/m"
    cp "$stubs/m" "$fx/$ws/lake-manifest.json"
  done
  cat >>"$fx/core/lakefile.toml" <<'EOF'

[[require]]
name = "cslib"
git = "https://github.com/leanprover/cslib"
rev = "v4.35.0" # follows mathlib

[[require]]
name = "stays"
git = "https://example.invalid/stays"
rev = "v4.34.0"

[[require]]
name = "branch"
git = "https://example.invalid/branch"
rev = "main"
EOF
  mkdir -p "$fx/core/.lake/packages/cslib" "$fx/core/.lake/packages/stays" "$fx/core/.lake/packages/branch"
  printf '%s\n' "$old" >"$fx/core/.lake/packages/cslib/lean-toolchain"
  printf '%s\n' "$candidate" >"$fx/core/.lake/packages/stays/lean-toolchain"
  printf '%s\n' "$candidate" >"$fx/core/.lake/packages/branch/lean-toolchain"
}

case_follower_moves() {
  local out code
  prepare yes "$rev_old" agree 1
  add_followers "$fx"
  set +e
  out=$(run_bump "$fx" "$stubs" "$version" 2>&1)
  code=$?
  set -e
  [ "$code" -eq 0 ] || { printf '%s\n' "$out" >&2; return 1; }
  [ "$(sed -n '/^name = "cslib"/,/^rev/{/^rev/p;}' "$fx/core/lakefile.toml")" = 'rev = "v4.36.0-rc2" # follows mathlib' ] \
    || { printf 'cslib rev did not move\n' >&2; return 1; }
  grep -qxF 'rev = "v4.34.0"' "$fx/core/lakefile.toml"
  grep -qxF 'rev = "main"' "$fx/core/lakefile.toml"
  grep -qF 'ls-remote --tags https://github.com/leanprover/cslib refs/tags/v4.36.0-rc2' "$GIT_LOG"
  if grep 'example.invalid' "$GIT_LOG" >&2; then
    printf 'git was asked about a library that does not follow\n' >&2
    return 1
  fi
  [ ! -s "$LAKE_LOG" ]
  set +e
  out=$(run_bump "$fx" "$stubs" --lock 2>&1)
  code=$?
  set -e
  [ "$code" -eq 0 ] || { printf '%s\n' "$out" >&2; return 1; }
  grep -qx 'update core: lake update mathlib cslib' <<<"$out"
  grep -qx 'lock: the manifests agree' <<<"$out"
  [ "$(cat "$fx/core/.lake/packages/cslib/lean-toolchain")" = "$candidate" ]
}

case_follower_tag_missing() {
  local out code before after
  prepare yes "$rev_old" agree 1
  add_followers "$fx"
  export GIT_TAG_ABSENT_URL=https://github.com/leanprover/cslib
  before=$stubs/before
  after=$stubs/after
  snapshot "$fx" "$before"
  set +e
  out=$(run_bump "$fx" "$stubs" "$version" 2>&1)
  code=$?
  set -e
  snapshot "$fx" "$after"
  [ "$code" -eq 3 ] || { printf 'exit %s\n%s\n' "$code" "$out" >&2; return 1; }
  grep -qx "cslib has no tag $version yet" <<<"$out"
  cmp -s "$before" "$after"
  [ ! -s "$LAKE_LOG" ]
}

# What the nightly canary hit from 8 Dec 2026: lake updated mathlib alone, so cslib stayed on the
# old toolchain. check_packages must still catch a library that lake left behind.
case_follower_left_behind() {
  local out code
  prepare yes "$rev_old" stale 1
  add_followers "$fx"
  run_bump "$fx" "$stubs" "$version" >/dev/null
  set +e
  out=$(run_bump "$fx" "$stubs" --lock 2>&1)
  code=$?
  set -e
  [ "$code" -eq 1 ] || { printf 'exit %s\n%s\n' "$code" "$out" >&2; return 1; }
  grep -qx 'update core: lake update mathlib cslib' <<<"$out"
  grep -qxF "cslib: lean-toolchain is $old, candidate is $candidate" <<<"$out"
}

case_discovery() {
  local installer=$root/.github/scripts/install-toolchains.sh
  prepare yes "$rev_old" agree 1
  cd "$fx"
  "$installer" --list >"$stubs/paths"
  tr '\0' '\n' <"$stubs/paths" | sort >"$stubs/got"
  printf '%s\n' lean-toolchain {examples/acme,cli/proofs,eval/{score,mutants,diff,extra,yaml-oracle},run}/lean-toolchain |
    sort >"$stubs/want"
  cmp "$stubs/want" "$stubs/got"
  # The installer remains usable without a Lean compiler.
  cat >"$stubs/elan" <<'STUB'
#!/bin/sh
printf '%s\n' "$*" >> "$GIT_LOG"
STUB
  chmod +x "$stubs/elan"
  HOME="$stubs/home" PATH="$stubs:$PATH" "$installer"
  printf '%s\n' 'toolchain install leanprover/lean4:v4.32.0' "toolchain install $old" >"$stubs/want"
  cmp "$stubs/want" "$GIT_LOG"
  mkdir unsafe
  ln -s ../lean-toolchain unsafe/lean-toolchain
  if "$installer" --list >/dev/null 2>&1; then return 1; fi
  rm unsafe/lean-toolchain
  ln lean-toolchain unsafe/lean-toolchain
  if "$installer" --list >/dev/null 2>&1; then return 1; fi
  rm unsafe/lean-toolchain
  mkdir 'two words'
  cp lean-toolchain 'two words/lean-toolchain'
  if "$installer" --list >/dev/null 2>&1; then return 1; fi
}

case_bootstrap() {
  local bin name
  prepare yes "$rev_old" agree 1
  # Empty home and an explicit PATH without Lean. The first step must reach
  # the installer, use the original pin and carry its seal across setup.
  bin=$stubs/bin
  mkdir -p "$bin" "$fx/.github/scripts" "$fx/gate/MitosGate"
  cp "$script" "$root/.github/scripts/install-toolchains.sh" "$fx/.github/scripts/"
  cp "$root/gate/MitosGate/Upgrade.lean" "$fx/gate/MitosGate/"
  for name in bash dirname cat mktemp rm cp mkdir chmod stat find sed sort cut sha256sum; do
    ln -s "$(command -v "$name")" "$bin/$name"
  done
  cat >"$fx/.github/scripts/install-elan.sh" <<'BOOT'
#!/bin/bash
set -eu
mkdir -p "$HOME/.elan/bin"
cat >"$HOME/.elan/bin/elan" <<'ELAN'
#!/bin/bash
echo "$*" >>"$GIT_LOG"
ELAN
cat >"$HOME/.elan/bin/lean" <<'LEAN'
#!/bin/bash
set -eu
[[ $ELAN_TOOLCHAIN == leanprover/lean4:v4.35.0 ]]
if [[ $1 == --print-prefix ]]; then
  echo "$HOME/.elan"
else
  [[ $3 == --run && $5 == v4.36.0-rc2 ]]
  echo '{}' >.lake/mitos-upgrade.json
fi
LEAN
chmod +x "$HOME/.elan/bin/"*
BOOT
  chmod +x "$fx/.github/scripts/install-elan.sh"
  cd "$fx"
  export PATH=$bin HOME=$stubs/home GITHUB_ENV=$stubs/workflow-env
  .github/scripts/bump-lean.sh "$version"
  [[ -s $GIT_LOG && -s $GITHUB_ENV ]]
  echo '{"resolved":[]}' >.lake/mitos-upgrade.json
  if .github/scripts/bump-lean.sh --lock 2>"$stubs/refusal"; then return 1; fi
  [[ $(<"$stubs/refusal") == 'upgrade plan changed after preparation' ]]
  rm .lake/mitos-upgrade.{json,sha256}
  "$stubs/bin/cp" lean-toolchain "$stubs/victim"
  /bin/ln -s "$stubs/victim" .lake/mitos-upgrade.json
  if .github/scripts/bump-lean.sh "$version" 2>/dev/null; then return 1; fi
  [[ $(<"$stubs/victim") == "$old" ]]
}

case_failed_find() {
  prepare yes "$rev_old" agree 1
  cat >"$stubs/find" <<'STUB'
#!/bin/bash
printf './lean-toolchain\0'
exit 7
STUB
  chmod +x "$stubs/find"
  snapshot "$fx" "$stubs/before"
  if (cd "$fx" && PATH="$stubs:$PATH" "$script" "$version"); then return 1; fi
  if (cd "$fx" && PATH="$stubs:$PATH" "$root/.github/scripts/install-toolchains.sh"); then return 1; fi
  snapshot "$fx" "$stubs/after"
  cmp "$stubs/before" "$stubs/after"
}

case_missing_direct() {
  local omit=$1 code=0 out
  prepare yes "$rev_old" agree 1
  add_followers "$fx"
  if [[ $omit == all ]]; then
    printf 'name = "mitos-core"\n' >"$fx/core/lakefile.toml"
  else
    sed -i '/^name = "cslib"/,/^rev/c name = "other-path"\npath = "../other-path"' "$fx/core/lakefile.toml"
  fi
  # Model the tracked inventory sent by the Git checkout adapter.
  (cd "$fx" && find . -name .lake -prune -o \
    \( -name lean-toolchain -o -name lakefile.toml -o -name lake-manifest.json \) -printf '%P\0') >"$stubs/inventory"
  out=$(run_bump "$fx" "$stubs" "$version" 2>&1) || code=$?
  [[ $code == 1 && $out == *'core declarations omit or disagree'* ]] || { printf '%s\n' "$out" >&2; return 1; }
  [[ ! -s $GIT_LOG && ! -s $LAKE_LOG && $(<"$fx/lean-toolchain") == "$old" ]]
}

case_bad_toml() {
  local malformed=$1
  prepare yes "$rev_old" agree 1
  printf '\n%s\n' "$malformed" >>"$fx/core/lakefile.toml"
  snapshot "$fx" "$stubs/before"
  if run_bump "$fx" "$stubs" "$version" >"$stubs/out" 2>&1; then return 1; fi
  grep -Eq 'malformed TOML|duplicate or invalid package|ambiguous|unsupported|missing or invalid rev' "$stubs/out"
  snapshot "$fx" "$stubs/after"
  cmp "$stubs/before" "$stubs/after"
  [[ ! -s $GIT_LOG && ! -s $LAKE_LOG ]]
}

case_toml_forms() {
  prepare yes "$rev_old" agree 1
  add_followers "$fx"
  local file=$fx/core/lakefile.toml
  sed -i -e 's/^\[\[require\]\] # mathlib/  [[ require ]] # mathlib 漢字 🧵/' \
    -e "s/^name = \"mathlib\"/    \"name\" = 'mathlib'/" \
    -e "s/^rev = \"v4.35.0\"/  \"rev\" = 'v4.35.0'/" \
    -e 's/# pin/# naïve λ/' -e 's/$/\r/' "$file"
  truncate -s -2 "$file"
  sed "s/'v4.35.0'/\"$version\"/" "$file" >"$stubs/expected"
  run_bump "$fx" "$stubs" "$version" >/dev/null
  cmp "$file" "$stubs/expected"
  grep -qF 'ls-remote --tags' "$GIT_LOG"
}

case_lock_failure() {
  local mode=$1 msg=$2 out code=0
  prepare yes "$rev_old" "$mode" 1
  add_followers "$fx"
  run_bump "$fx" "$stubs" "$version" >/dev/null
  case "$mode" in
    edited) sed -i '/^name = "cslib"/,/^rev/s/^rev = .*/rev = "v4.35.0"/' "$fx/core/lakefile.toml" ;;
    stripped) jq '.resolved = []' "$fx/.lake/mitos-upgrade.json" >"$stubs/p"
              cp "$stubs/p" "$fx/.lake/mitos-upgrade.json" ;;
  esac
  out=$(run_bump "$fx" "$stubs" --lock 2>&1) || code=$?
  [[ $code == 1 && $out == *"$msg"* ]] || { printf '%s\n' "$out" >&2; return 1; }
  if [[ $mode == edited || $mode == stripped ]]; then [[ ! -s $LAKE_LOG ]]; fi
  if [[ $mode != lockfail ]]; then ! grep -q $'\texe ' "$LAKE_LOG"; fi
}

check_workflow() {
  local lanes=$root/.github/scripts/ci-lane.sh
  local canary phase1 setup lockstep
  canary=$(awk 'BEGIN { p = 0 } /^  canary:/ { p = 1 } p' "$root/.github/workflows/canary.yml")
  # grep -q and awk can exit on the first match. A piped writer can then fail under pipefail.
  grep -q 'for f in lean-toolchain examples/acme/lean-toolchain eval/mutants/lean-toolchain' <<<"$canary" \
    && { printf 'canary still rewrites three toolchain files\n' >&2; return 1; }
  phase1=$(awk '/bump-lean\.sh "\$VERSION"/ { print NR; exit }' <<<"$canary")
  setup=$(awk '/\.\/\.github\/actions\/setup/ { print NR; exit }' <<<"$canary")
  lockstep=$(awk '/bump-lean\.sh --lock/ { print NR; exit }' <<<"$canary")
  if [ -z "$phase1" ] || [ -z "$setup" ] || [ -z "$lockstep" ]; then
    printf 'canary is missing a bump phase\n' >&2
    return 1
  fi
  if [ "$phase1" -ge "$setup" ] || [ "$setup" -ge "$lockstep" ]; then
    printf 'canary phases are out of order\n' >&2
    return 1
  fi
  grep -q 'waiting for Mathlib' <<<"$canary" \
    || { printf 'canary has no waiting summary\n' >&2; return 1; }
  grep -q 'Early warning, not a failure of main' <<<"$canary" \
    || { printf 'canary dropped the FAILED summary\n' >&2; return 1; }
  grep -Fxq '          lake build --wfail' <<<"$canary" \
    || { printf 'canary dropped lake build\n' >&2; return 1; }
  [[ $canary == *$'\n          lake build --wfail LintLibraries\n          lake exe mitos-gate cheats --jobs 4\n'* ]] \
    || { printf 'canary must build the lint libraries before judging cheats\n' >&2; return 1; }
  grep -qE '^  step "[^"]*" \.github/scripts/bump-lean\.test\.sh$' "$lanes" \
    || { printf 'CI does not run the bump test (ci-lane.sh rules)\n' >&2; return 1; }
  grep -qE '^  step "[^"]*" \.github/scripts/bump-lean\.test\.sh --planner --if-changed$' "$lanes" \
    || { printf 'CI does not run the planner cases (ci-lane.sh core)\n' >&2; return 1; }
}

run_case() {
  local name=$1 status
  shift
  set +e
  ( set -euo pipefail; "$@" )
  status=$?
  set -e
  if [ "$status" -eq 0 ]; then
    printf 'ok %s\n' "$name"
    pass=$((pass + 1))
  else
    printf 'FAIL %s\n' "$name" >&2
    fail=$((fail + 1))
  fi
}

assert_harness_fails_closed() {
  local before_fail=$fail before_pass=$pass
  swallow() {
    false
    true
  }
  run_case harness swallow >/dev/null 2>&1
  [ "$fail" -eq $((before_fail + 1)) ]
  fail=$before_fail
  pass=$before_pass
}

check_workflow
assert_harness_fails_closed
if [[ $# == 0 ]]; then
  run_case "read-only discovery and installation without Lean" case_discovery
  run_case "canary bootstraps the original pin and rejects a changed plan" case_bootstrap
  run_case "failed discovery never installs or rewrites a partial list" case_failed_find
  exit "$fail"
fi
[[ $1 == --planner && ( $# == 1 || ( $# == 2 && $2 == --if-changed ) ) ]]
if [[ ${2:-} == --if-changed && ${GITHUB_EVENT_NAME:-} == pull_request ]] &&
  git -C "$root" diff --quiet HEAD^1 HEAD -- .github/scripts/{bump-lean,bump-lean.test,install-elan,install-toolchains}.sh \
    gate/MitosGate/Upgrade.lean '*lean-toolchain' '*lake-manifest.json' '*lakefile.toml'; then
  echo 'No upgrade file changed, so the planner cases are left to the daily run on main.'
  exit 0
fi
unset VERSION MITOS_UPGRADE_SEAL
prefix=$(lean --print-prefix)
lib=$root/.lake/build/lib/lean
run_case "every tracked workspace is updated" case_all_workspaces
run_case "tag exists" case_tag_exists
run_case "tag missing" case_tag_missing
run_case "no mathlib require" case_no_mathlib
run_case "example manifest disagrees" case_manifest_disagrees examples/acme
run_case "runner manifest disagrees" case_manifest_disagrees run
run_case "a shared workspace cannot drop core packages" case_manifest_disagrees eval/score empty
run_case "eval/diff refuses a checked-in core manifest" case_diff_manifest lake-manifest.json git
run_case "eval/diff refuses core's exact Git pins after update" case_diff_manifest next-manifest git
run_case "eval/diff refuses an acme path dependency" case_diff_manifest next-manifest path
run_case "eval/diff refuses core's packages directory" case_diff_manifest next-manifest shared
run_case "eval/diff refuses invalid JSON" case_diff_manifest next-manifest malformed
run_case "eval/diff refuses multiple JSON documents" case_diff_manifest next-manifest extra
run_case "phase 1 never calls lake" case_phase1_never_calls_lake
run_case "predicate selects yaml-oracle" case_predicate_selects_yaml_oracle
run_case "package toolchain mismatch" case_package_mismatch
run_case "a library on the toolchain's tag moves with mathlib" case_follower_moves
run_case "a library with no candidate tag waits" case_follower_tag_missing
run_case "a library left on the old toolchain fails" case_follower_left_behind
run_case "an empty Git declaration list cannot skip a tracked upgrade" case_missing_direct all
run_case "a missing direct follower stops a tracked upgrade" case_missing_direct cslib
run_case "unterminated table" case_bad_toml '[[require]'
run_case "missing revision" case_bad_toml $'[[require]]\nname = "extra"\ngit = "https://example.invalid"'
run_case "duplicate revision" case_bad_toml 'rev = "again"'
run_case "duplicate mathlib" case_bad_toml $'[[require]]\nname = "mathlib"'
run_case "ambiguous dependency source" case_bad_toml $'git = "https://example.invalid"'
run_case "valid TOML variants" case_toml_forms
run_case "a follower edited between phases fails before Lake" case_lock_failure edited 'differs from upgrade plan'
run_case "an empty tag plan cannot bypass updates" case_lock_failure stripped 'incomplete or ambiguous'
run_case "an update failure stops the checks" case_lock_failure failed 'lake update failed'
run_case "a candidate rewritten by Lake fails" case_lock_failure drift 'differs from upgrade plan'
run_case "identically wrong manifest revisions fail" case_lock_failure moved 'differs from resolved tags'
run_case "duplicate manifest entries fail" case_lock_failure duplicate 'duplicate package'
run_case "a failed lock build fails the upgrade" case_lock_failure lockfail 'lock: build or verification failed'
printf '%s passed, %s failed\n' "$pass" "$fail"
[ "$fail" -eq 0 ]
