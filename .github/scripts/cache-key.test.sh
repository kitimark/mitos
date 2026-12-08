#!/usr/bin/env bash
# With an argument (a copy of the repository root) it checks that copy; with none it checks this
# repository and then that each mutation below fails.
set -euo pipefail

here=$(cd "$(dirname "$0")/../.." && pwd)
fail() { printf 'FAIL %s\n' "$*" >&2; exit 1; }

check() {
  local gh=$1/.github work
  local wf=$gh/workflows/ci.yml mc=$gh/workflows/main-cache.yml act=$gh/actions/setup/action.yml
  work=$(mktemp -d); trap 'rm -rf "$work"' RETURN
  job() { awk -v t="  $1:" '/^  [a-z0-9-]+:$/ { in_ = ($0 == t) } in_' "$2"; }

  count() { grep -rhoE "$1" "$gh/workflows" "$gh/actions" | wc -l; }
  [ "$(count 'actions/cache/save@')" = 1 ] || fail "not exactly one tree save"
  [ "$(count 'actions/cache/restore@')" = 2 ] || fail "not exactly one tree restore besides main-cache's lookup"
  [ "$(count 'actions/cache@')" = 1 ] || fail "a cache other than the bubblewrap .deb"
  grep -qF 'key: ${{ steps.bwrap.outputs.key }}' "$act" || fail "the one plain cache is not the bubblewrap .deb"
  grep -qE 'actions/cache' "$wf" && fail "ci.yml names a cache action"

  grep -v '^ *#' "$mc" | cmp -s - <(cat <<'WRITER'
name: main-cache

on:
  push:
    branches: [main]
  workflow_run:
    workflows: [Land]
    types: [completed]
  workflow_dispatch:

permissions: {}

jobs:
  dispatch:
    if: >-
      github.event.workflow_run.event == 'issue_comment' &&
      github.event.workflow_run.conclusion == 'success'
    runs-on: ubuntu-24.04
    timeout-minutes: 5
    permissions:
      actions: write
    steps:
      - env:
          GH_TOKEN: ${{ github.token }}
          GH_REPO: ${{ github.repository }}
        run: gh workflow run main-cache.yml --ref main

  build:
    if: github.ref == 'refs/heads/main' && github.event_name != 'workflow_run'
    concurrency:
      group: main-cache
    runs-on: ubuntu-24.04
    timeout-minutes: 30
    permissions:
      contents: read
    env:
      LAKE_NO_CACHE: '1'
    steps:
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0
        with:
          persist-credentials: false
      - id: setup
        uses: ./.github/actions/setup
        with:
          tree: cache
      - name: Build the gate once, and pack the tree
        run: .github/scripts/ci-lane.sh build
      - name: Save the tree as main's cache
        if: github.ref == 'refs/heads/main'
        uses: actions/cache/save@0057852bfaa89a56745cba8c7296529d2fc39830 # v4.3.0
        with:
          path: ${{ runner.temp }}/lake-tree.tar.zst
          key: ${{ steps.setup.outputs.key }}
      - name: Fail unless main's cache now holds this key
        uses: actions/cache/restore@0057852bfaa89a56745cba8c7296529d2fc39830 # v4.3.0
        with:
          path: ${{ runner.temp }}/lake-tree.tar.zst
          key: ${{ steps.setup.outputs.key }}
          lookup-only: true
          fail-on-cache-miss: true
WRITER
) || fail "main-cache.yml is not exactly the main-only writer"
  [ "$(grep -rlF 'workflows: [Land]' "$gh/workflows")" = "$mc" ] || fail "a workflow other than main-cache follows Land"
  grep -qE '^ +workflow_run:' "$wf" && fail "ci.yml follows another workflow"

  job build "$wf" >"$work/build"
  grep -qFx '        run: .github/scripts/ci-lane.sh build' "$work/build" || fail "ci's build job does not build as main-cache does"
  grep -A2 -Fx '      - uses: ./.github/actions/setup' "$work/build" | grep -qFx '          tree: cache' \
    || fail "ci's build job does not start from main's tree"
  grep -qFx '          path: ${{ runner.temp }}/lake-tree.tar.zst' "$work/build" || fail "build does not hand over the packed tree"

  grep -qFx "        PREFIX: lake-tree-\${{ hashFiles('**/lean-toolchain', '**/lake-manifest.json') }}-" "$act" \
    || fail "the key does not hash every toolchain and manifest"
  grep -qFx '        path: ${{ runner.temp }}/lake-tree.tar.zst' "$act" || fail "setup restores another path"
  grep -qFx '        restore-keys: ${{ steps.key.outputs.prefix }}' "$act" || fail "setup does not fall back to main's newest tree"
  awk '/- name: Key of this commit/ { k = NR } /- name: Restore main/ { r = NR } /- name: Unpack the tree/ { u = NR }
       END { exit !(k && r && u && k < r && r < u) }' "$act" || fail "the key is computed after a tree is restored or unpacked"

  [ "$(grep -rlF 'name: lake-tree' "$gh/workflows" "$gh/actions" | sort | tr '\n' ' ')" = "$act $wf " ] \
    || fail "a workflow other than ci reads or writes lake-tree"
  [ "$(grep -cFx '          name: lake-tree' "$wf")" = 2 ] || fail "ci names lake-tree outside build and prove"
  job prove "$wf" | grep -qFx '          name: lake-tree' || fail "prove does not read the build job's tree"

  grep -rqE '^ +(save|cache): ' "$gh/workflows" && fail "a workflow passes a retired setup input"
  job lane "$wf" | grep -A2 -Fx '      - uses: ./.github/actions/setup' | grep -qFx '          tree: artifact' \
    || fail "the lanes do not take this run's tree"
  return 0
}

if [ $# -eq 1 ]; then check "$1"; exit; fi
check "$here"
printf 'ok   the tree contract holds\n'

scratch=$(mktemp -d); trap 'rm -rf "$scratch"' EXIT
mutate() {  # name file old new
  local copy=$scratch/$1
  mkdir -p "$copy" && cp -r "$here/.github" "$copy/"
  python3 -I -c 'import sys,pathlib; p=pathlib.Path(sys.argv[1]); s=p.read_text() if p.exists() else ""; assert sys.argv[2] in s, sys.argv[2]; p.write_text(s.replace(sys.argv[2], sys.argv[3], 1))' \
    "$copy/$2" "$3" "$4"
  if (check "$copy") >/dev/null 2>&1; then fail "mutation $1 passed"; fi
  printf 'ok   refuses %s\n' "$1"
}
wf=.github/workflows/ci.yml mc=.github/workflows/main-cache.yml act=.github/actions/setup/action.yml
mutate save-any-ref "$mc" "        if: github.ref == 'refs/heads/main'" '        if: always()'
mutate writer-any-ref "$mc" "    if: github.ref == 'refs/heads/main' && " '    if: '
mutate writer-on-workflow-run "$mc" " && github.event_name != 'workflow_run'" ''
mutate dispatch-after-failed-land "$mc" "      github.event.workflow_run.conclusion == 'success'" '      true'
mutate dispatch-follows-any-land "$mc" "      github.event.workflow_run.event == 'issue_comment' &&"$'\n' ''
mutate dispatch-other-ref "$mc" 'run: gh workflow run main-cache.yml --ref main' 'run: gh workflow run main-cache.yml --ref "${{ github.event.workflow_run.head_branch }}"'
mutate dispatch-more-commands "$mc" 'run: gh workflow run main-cache.yml --ref main' 'run: gh workflow run main-cache.yml --ref main && gh workflow run ci.yml --ref main'
mutate dispatch-checks-out "$mc" $'    steps:\n      - env:' $'    steps:\n      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262\n      - env:'
mutate dispatch-wider-token "$mc" $'      actions: write\n' $'      actions: write\n      contents: write\n'
mutate save-unverified "$mc" $'      - name: Fail unless main\'s cache now holds this key\n        uses: actions/cache/restore@0057852bfaa89a56745cba8c7296529d2fc39830 # v4.3.0\n        with:\n          path: ${{ runner.temp }}/lake-tree.tar.zst\n          key: ${{ steps.setup.outputs.key }}\n          lookup-only: true\n          fail-on-cache-miss: true\n' ''
mutate verify-may-fail "$mc" $'      - name: Fail unless main\'s cache now holds this key\n' $'      - name: Fail unless main\'s cache now holds this key\n        continue-on-error: true\n'
mutate verify-never-fails "$mc" $'          fail-on-cache-miss: true\n' ''
mutate verify-prefix "$mc" $'          lookup-only: true\n' $'          lookup-only: true\n          restore-keys: lake-tree-\n'
mutate writer-unqueued "$mc" $'    concurrency:\n      group: main-cache\n' ''
mutate save-other-key "$mc" 'key: ${{ steps.setup.outputs.key }}' 'key: lake-tree-${{ github.sha }}'
mutate writer-other-build "$mc" '        run: .github/scripts/ci-lane.sh build' '        run: lake build && .github/scripts/ci-lane.sh build'
mutate writer-write-token "$mc" '      contents: read' '      contents: write'
mutate save-in-ci "$wf" '          compression-level: 0' $'          compression-level: 0\n      - uses: actions/cache/save@0057852bfaa89a56745cba8c7296529d2fc39830\n        with:\n          path: x\n          key: y'
mutate second-save .github/workflows/nightly.yml '      - uses: ./.github/actions/setup' \
  $'      - uses: actions/cache/save@0057852bfaa89a56745cba8c7296529d2fc39830\n      - uses: ./.github/actions/setup'
mutate second-restore .github/workflows/nightly.yml '      - uses: ./.github/actions/setup' \
  $'      - uses: actions/cache/restore@0057852bfaa89a56745cba8c7296529d2fc39830\n      - uses: ./.github/actions/setup'
mutate nightly-reads-tree .github/workflows/nightly.yml '      - uses: ./.github/actions/setup' \
  $'      - uses: actions/download-artifact@v4\n        with:\n          name: lake-tree\n      - uses: ./.github/actions/setup'
mutate key-one-file "$act" "hashFiles('**/lean-toolchain', '**/lake-manifest.json')" "hashFiles('lean-toolchain')"
mutate key-after-unpack "$act" $'    - name: Drop restored cheat and mutant logs\n' \
  $'    - name: Key of this commit\'s tree, again\n      shell: bash\n      run: true\n\n    - name: Drop restored cheat and mutant logs\n'
mutate lane-from-cache "$wf" '          tree: artifact' '          tree: cache'
mutate retired-input .github/workflows/nightly.yml '          tree: none' '          cache: "false"'
mutate ci-follows-land "$wf" $'  workflow_dispatch:\n' $'  workflow_dispatch:\n  workflow_run:\n    workflows: [Land]\n    types: [completed]\n'
mutate second-land-follower .github/workflows/owner-ping.yml 'on:' $'on:\n  workflow_run:\n    workflows: [Land]\n    types: [completed]'
