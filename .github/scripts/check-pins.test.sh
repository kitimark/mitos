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

"$script" --self-test >/dev/null
ok "self-test"

(cd "$root" && "$script")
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
ok "gate runs the pin check first after checkout"

grep -qFx '        run: .github/scripts/check-pins.test.sh' "$wf" \
  || fail "checks does not run the pin test"
ok "checks runs the failing case"
