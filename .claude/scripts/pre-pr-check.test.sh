#!/usr/bin/env bash
set -u

here=$(cd "$(dirname "$0")" && pwd)
script=$here/pre-pr-check.sh
root=$(cd "$here/../.." && pwd)
failed=0 passed=0
work=$(mktemp -d "${TMPDIR:-/tmp}/pre-pr-check-test.XXXXXX")
trap 'rm -rf "$work"' EXIT
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export GIT_AUTHOR_NAME=test GIT_AUTHOR_EMAIL=test@example.invalid
export GIT_COMMITTER_NAME=test GIT_COMMITTER_EMAIL=test@example.invalid
r=$work/repo

pass() { echo "ok    $1"; passed=$((passed + 1)); }
fail() { echo "FAIL  $1"; failed=$((failed + 1)); }
g() { git -C "$r" "$@"; }
put() { mkdir -p "$(dirname "$r/$1")" && printf '%s\n' "$2" >"$r/$1"; }
commit() { g add -A && g commit -q -m "$1"; }
check() { out=$(cd "$r" && "$script" --base main "$@" 2>&1); code=$?; }
want() { if [ "$code" -eq "$2" ]; then pass "$1: exit $2"; else fail "$1: exit $code, wanted $2: $out"; fi; }
has() { if grep -qF -- "$2" <<<"$out"; then pass "$1"; else fail "$1: no '$2' in: $out"; fi; }
hasnt() { if grep -qF -- "$2" <<<"$out"; then fail "$1: '$2' in: $out"; else pass "$1"; fi; }
lines() {
  local got
  got=$(grep -c "^pre-pr-check: $2:" <<<"$out")
  if [ "$got" -eq "$3" ]; then pass "$1"; else fail "$1: $got $2 lines, wanted $3: $out"; fi
}

fresh() {
  rm -rf "$r"
  git init -q -b main "$r"
  put .github/workflows/ci.yml 'name: ci
on: push
jobs:
  checks:
    runs-on: ubuntu-24.04
    steps:
      - run: .claude/scripts/old.test.sh'
  put .claude/scripts/old.test.sh '#!/usr/bin/env bash'
  put docs/process.md '# Process

| Check | Command |
|---|---|
| The old script works | `.claude/scripts/old.test.sh` |

The cheat case `eval/cheats/model_implemented_by` sets `run := honestRun` from its `def honestRun`.

The table is not the full list. CI also runs the script
tests under `.github/scripts/` (`*.test.sh`).'
  put README.md 'Run `scripts/watch.sh` to watch. TeamCity builds each push.
`scripts/other.sh` is the other one.'
  put docs/carry.md 'A `Push.rebase` is the updater'"'"'s force-push.
Ask TeamCity again when it pauses.
Run `old.sh` first.
Then ask TeamCity for a summary.'
  put scripts/runner.sh '#!/usr/bin/env bash
check_guards() { echo guards; }
check_guards'
  put scripts/watch.sh '#!/usr/bin/env bash
# Usage: watch.sh <dir>'
  put scripts/old.sh '#!/usr/bin/env bash'
  put scripts/new.sh '#!/usr/bin/env bash'
  put scripts/other.sh '#!/usr/bin/env bash'
  put tasks/cheat-runner.md 'The runner calls `check_guards` before each case; a run reads `r.output`.
It proves the sum with `Nat.add_comm`.
Run `old.sh` first; `walk_plain` and `MitosGate.Util` help.'
  put gate/Carry.lean 'inductive Push where
  | rebase
  | plain

def walk (p : Push) : Nat := match p with
  | Push.rebase => 1
  | Push.plain => 0

theorem walk_rebase : walk Push.rebase = 1 := by simp [walk, Nat.add_comm]

def out (r : Result) : String := r.output'
  put gate/MitosGate/Util.lean 'def u := 1'
  put gate/Read.lean 'import MitosGate.Util

theorem walk_plain_zero : walk Push.plain = 0 := by simp [walk, walk_plain]

theorem comm (a b : Nat) : a + b = b + a := Nat.add_comm a b'
  put eval/cheats/model_implemented_by/Plugins/Model.lean 'def honestRun (s : String) : List Nat := []

def plugin := honestRun'
  put ops/runs/README.md '# Run logs'
  put ops/runs/2026-11-08/a-builder-1.json '{"task":"a","note":"calls check_guards"}'
  put reports/old.md 'The first runner called `check_guards`.'
  put gate/shadow-fixtures/record.json '{"body":"check_guards ran"}'
  commit base
  g checkout -q -b feat
}

fresh
check
want "a head with no change" 0
has "it says the head is clean" "pre-pr-check: clean at "
check --bogus
want "an unknown flag" 2
check --base nope
want "a base that is not a commit" 2
has "it says the base is missing" "no commit nope"
check --task "$work/missing.md"
want "a task file that does not exist" 2

fresh
put scripts/runner.sh '#!/usr/bin/env bash
checkGuards() { echo guards; }
checkGuards'
put ops/runs/2026-11-29/a-builder-2.json '{"task":"a","note":"renames check_guards"}'
put gate/watch-fixtures/record.json '{"body":"check_guards ran"}'
commit "rename check_guards"
check
want "#173: a function renamed, its task file left behind (a new run record and fixture name it)" 1
has "it names the old name, the new one and the line left behind" \
  'pre-pr-check: stale-name: `check_guards` became `checkGuards` in the diff, but it is still in tasks/cheat-runner.md:1'
lines "it reports the name once" stale-name 1
hasnt "it does not search the run records" "ops/runs/"
hasnt "it does not search reports/" "reports/old.md"
hasnt "it does not search a fixtures folder" "shadow-fixtures"
hasnt "it prints no clean line with a finding" "clean at"
put tasks/cheat-runner.md 'The runner calls `checkGuards` before each case.'
check
want "a fix left uncommitted does not count: it reads HEAD" 1

fresh
put eval/cheats/model_implemented_by/Plugins/Model.lean 'def run (s : String) : List Nat := []

def plugin := run'
commit "rename honestRun"
check
want "#173: a def renamed to a plain word, docs/process.md left behind" 1
has "it names docs/process.md" '`honestRun` became `run` in the diff, but it is still in docs/process.md:7'

fresh
put gate/Carry.lean 'inductive Push where
  | updaterForcePush
  | plain

def walk (p : Push) : Nat := match p with
  | Push.updaterForcePush => 1
  | Push.plain => 0

theorem walk_rebase : walk Push.updaterForcePush = 1 := by simp [walk, Nat.add_comm]

def out (r : Result) : String := r.output'
commit "rename Push.rebase"
check
want "#175: a constructor renamed, a doc left behind" 1
has "it names the doc" '`Push.rebase` became `Push.updaterForcePush` in the diff, but it is still in docs/carry.md:1'

fresh
g mv scripts/watch.sh scripts/watch-github.sh
commit "rename watch.sh"
check
want "a renamed file that the README still names" 1
has "it names the README" '`watch.sh` became `watch-github.sh` in the diff, but it is still in README.md:1'
has "it names the renamed file's own usage line, though the diff touched it" \
  'still in README.md:1, scripts/watch-github.sh:2'

fresh
g checkout -q main
put docs/start.md 'The runner starts with check_guards.'
commit "a sentence that ends with the name"
g checkout -q -B feat main
put docs/start.md 'The runner starts with checkGuards.'
commit "rename it in prose"
check
want "a rename at the end of a sentence" 1
has "it drops the full stop from the name" \
  '`check_guards` became `checkGuards` in the diff, but it is still in scripts/runner.sh:2, scripts/runner.sh:3, tasks/cheat-runner.md:1'

fresh
g mv scripts/watch.sh scripts/watch-github.sh
put docs/carry.md 'A `Push.rebase` is the updater'"'"'s force-push.
Ask TeamCity again when it pauses.
Run `old.sh` first.
Then ask TeamCity for a summary.
`watch.sh` is now `watch-github.sh`.'
commit "rename watch.sh and say so"
check
want "an old name that an added line names on purpose" 0

fresh
mkdir -p "$r/tools"
g mv scripts/other.sh tools/other.sh
commit "move other.sh"
check
want "a moved file that the README still names by its old path" 1
has "it names the old path" '`scripts/other.sh` became `tools/other.sh` in the diff, but it is still in README.md:2'

fresh
put scripts/runner.sh '#!/usr/bin/env bash
checkGuards() { echo guards; }
checkGuards'
put tasks/cheat-runner.md 'The runner calls `checkGuards` before each case; a run reads `r.output`.
It proves the sum with `Nat.add_comm`.
Run `old.sh` first; `walk_plain` and `MitosGate.Util` help.'
commit "rename check_guards everywhere"
check
want "a rename that follows every live mention (history keeps the old name)" 0

fresh
put scripts/runner.sh '#!/usr/bin/env bash'
commit "drop check_guards"
check
want "a pure deletion is not a rename" 0

fresh
put scripts/runner.sh '#!/usr/bin/env bash
checkGuards() { echo guards; }
check_guards'
commit "rename the definition only"
check
want "a name left in a file the diff touched is the drift reviewer's" 0

fresh
put docs/carry.md 'A `Push.rebase` is the updater'"'"'s force-push.
Ask Sonnet again when it pauses.
Run `new.sh` first.
Then ask GitHub Actions for a summary.'
commit "reword"
check
want "a swap for a plain word in prose, one name for two words, and a file that still exists" 0

fresh
put gate/Carry.lean 'inductive Push where
  | rebase
  | plain

def walk (p : Push) : Nat := match p with
  | Push.rebase => 1
  | Push.plain => 0

theorem walk_rebase : walk Push.rebase = 1 := by simp [walk, Nat.add_assoc]

def out (r : Result) : String := r.stdout'
put gate/Read.lean 'import MitosGate.Text

theorem walk_plain_zero : walk Push.plain = 0 := by simp [walk, walk_zero]

theorem comm (a b : Nat) : a + b = b + a := Nat.add_left_comm a b'
commit "proof and local edits"
check
want "a library lemma, a local's member, a simp-set lemma and a module that is still a file" 0

fresh
put gate/runlog-test.sh '#!/usr/bin/env bash'
commit "add the runlog test"
check
want "#54: a test script with no CI step" 1
lines "it reports the one missing CI step" untested-script 1
has "it says no workflow runs it" \
  "pre-pr-check: untested-script: gate/runlog-test.sh: no workflow under .github/workflows/ runs it"

fresh
put .claude/scripts/new.test.sh '#!/usr/bin/env bash'
printf '      - run: .claude/scripts/new.test.sh\n' >>"$r/.github/workflows/ci.yml"
commit "add a test with a CI step only"
check
want "a test script with a CI step and no docs/process.md row: process.md holds rules only" 0

fresh
put .claude/scripts/new.test.sh '#!/usr/bin/env bash'
printf '      - run: .claude/scripts/new.test.sh\n' >>"$r/.github/workflows/ci.yml"
printf '| The new script works | `.claude/scripts/new.test.sh` |\n' >>"$r/docs/process.md"
commit "add a wired test"
check
want "a test script with a CI step and a docs row" 0

fresh
put .claude/scripts/new.test.sh '#!/usr/bin/env bash'
put .github/scripts/ci-lane.sh 'rules() {
  step "The new script works" .claude/scripts/new.test.sh
}'
printf '| The new script works | `.claude/scripts/new.test.sh` |\n' >>"$r/docs/process.md"
commit "add a test that a CI lane runs"
check
want "a test script that ci-lane.sh runs, with a docs row" 0

fresh
put .claude/scripts/new.test.sh '#!/usr/bin/env bash'
put .github/scripts/other.sh 'rules() {
  step "The new script works" .claude/scripts/new.test.sh
}'
printf '| The new script works | `.claude/scripts/new.test.sh` |\n' >>"$r/docs/process.md"
commit "add a test that only a non-lane script names"
check
want "a test script that only a script other than ci-lane.sh names" 1
has "it says no workflow runs it" "new.test.sh: no workflow under .github/workflows/ runs it"

fresh
put gate/runlog-test.sh '#!/usr/bin/env bash'
put .github/scripts/gate-tests.py 'for f in sorted((root / "gate").glob("*-test.sh")): run(f)'
printf 'CI runs every `gate/*-test.sh` suite.\n' >>"$r/docs/process.md"
commit "add a gate suite"
check
want "a gate suite that gate-tests.py covers" 0

fresh
put .github/scripts/x.test.sh '#!/usr/bin/env bash'
printf '      - run: .github/scripts/x.test.sh\n' >>"$r/.github/workflows/ci.yml"
commit "add a github script test"
check
want "a .github/scripts test that a workflow runs" 0

rm -rf "$r"
git init -q -b main "$r"
if git -C "$root" archive HEAD .agents .claude | tar -x -C "$r"; then
  commit "the real .agents and .claude trees"
  g checkout -q -b feat
  printf 'One more rule.\n' >>"$r/.claude/skills/kitimark-mode/SKILL.md"
  commit "edit kitimark-mode in .claude only"
  check
  want "#717: kitimark-mode edited without its .agents copy" 1
  has "it passes on agents-skills.py check's fault" \
    "pre-pr-check: mirror: agents-skills.py check: StampMismatch: .claude/skills/kitimark-mode"
  g checkout -q main -- .claude/skills/kitimark-mode/SKILL.md
  check
  want "the same head with the edit undone only in the working tree: it checks HEAD's tree" 1
  g checkout -q HEAD -- .claude/skills/kitimark-mode/SKILL.md

  g checkout -q main
  g checkout -q -b feat2
  printf 'One more line.\n' >>"$r/.claude/skills/principle-split-by-topic/SKILL.md"
  (cd "$r" && python3 .agents/scripts/agents-skills.py sync >/dev/null)
  commit "edit principle-split-by-topic and sync its mirror"
  check
  want "a mirrored skill edited and synced" 0

  g checkout -q main
  g merge -q --ff-only feat
  g checkout -q -b feat3
  printf 'A readme line.\n' >>"$r/.claude/README.md"
  commit "touch .claude/README.md only"
  check
  want "a mirror broken on the base, and a diff outside the skill trees" 0
else
  fail "could not copy the .agents and .claude trees of $root"
fi

fresh
put ops/runs/2026-11-08/a-builder-1.json '{"task":"a","note":"edited"}'
commit "edit a record"
check
want "a record on the base edited" 1
has "it names the record and its status" "pre-pr-check: run-log: M ops/runs/2026-11-08/a-builder-1.json"

fresh
g rm -q ops/runs/2026-11-08/a-builder-1.json
commit "delete a record"
check
want "a record on the base deleted" 1
has "it says D" "pre-pr-check: run-log: D ops/runs/2026-11-08/a-builder-1.json"

fresh
put ops/runs/2026-11-29/a-builder-2.json '{"task":"a","note":"the correction"}'
printf 'One more line.\n' >>"$r/ops/runs/README.md"
commit "add a record"
check
want "a new record, and the README edited" 0

fresh
put tasks/T-1.md 'phase: 2
touches: scripts/runner.sh, docs/, this file
must_not_touch: gate/'
put scripts/runner.sh '#!/usr/bin/env bash
check_guards() { echo guards again; }
check_guards'
printf 'More process.\n' >>"$r/docs/process.md"
put ops/runs/2026-11-29/T-1-builder-1.json '{"task":"T-1"}'
put scripts/other.sh '#!/usr/bin/env bash
echo other'
commit "work on T-1"
check --task tasks/T-1.md
want "a changed file outside touches:" 1
lines "it reports only that file" touches 1
has "it names the file and the task" \
  "pre-pr-check: touches: scripts/other.sh is not in the touches: list of tasks/T-1.md"
check
want "the same head without --task" 0

fresh
put tasks/T-2.md 'touches: gate/MitosGate/{Watch,WatchCli}, gate/MitosGate/Hook/*.lean, .claude/scripts/watch.sh (new), gate/Main.lean (one import, one arm), watch-diff.intended; ops/runs/'
put gate/MitosGate/Watch.lean 'def a := 1'
put gate/MitosGate/WatchCli.lean 'def b := 1'
put gate/MitosGate/Hook/Types.lean 'def c := 1'
put .claude/scripts/watch.sh '#!/usr/bin/env bash'
put gate/Main.lean 'import MitosGate.Watch'
put .claude/scripts/watch-diff.intended 'x'
commit "work on T-2"
check --task "$r/tasks/T-2.md"
want "braces, a glob, a folder, notes in parentheses and a bare file name all cover" 0

fresh
put tasks/T-3.md 'phase: 2'
commit "a task with no touches"
check --task tasks/T-3.md
want "a task file with no touches: line" 1
has "it says so" "pre-pr-check: touches: tasks/T-3.md has no touches: line"

footer='_Generated by [Claude Code](https://claude.ai/code)_'
body() { printf '%s\n' "$1" >"$work/body.md"; check --body-file "$work/body.md"; }
lenses='- drift: sonnet-high, no findings
- pin: opus-high, no findings
- scope: sonnet-medium, no findings
- Comment Sicko: skipped, the diff adds no comments'
fresh

body "<!-- claude-projects-attribution: {\"github_login\":\"someone\"} -->
_Requested by **someone**_

Adds the check. The lock is generated by \`mitos-gate lock\`.

## Local review

- head: $(g rev-parse --short=7 HEAD)
$lenses

---
$footer"
want "the attribution header, prose that says generated by, and the footer" 0

for agent in Codex Cursor Antigravity; do
  body "Adds the check.

## Local review

- head: $(g rev-parse --short=7 HEAD)
$lenses

---
_Generated by ${agent}_"
  want "$agent's footer is accepted" 0
done

body "Adds the check.

$footer

---
_Generated by Codex_"
want "a provider footer does not allow a second attribution" 1
has "it names the duplicate attribution" "body: line 3 is another generated-by line"

body "Adds the check.

---
$footer

[Open in Cursor](https://cursor.com/agents?id=bc-00000000)"
want "#289: another tool's footer after ours" 1
has "it says the last line is not the footer" "pre-pr-check: body: the last line is not the footer"

body "Adds the check.

---
_Generated by Grok Bot (Mitos #129 Tracker)_"
want "#175's footer: another generator's line in place of ours" 1
has "it says the last line is not the footer" "body: the last line is not the footer"
has "it names the other generated-by line" "body: line 4 is another generated-by line"

body "Adds the check.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01FAKEsession

---
$footer"
want "the harness's attribution lines above our footer" 1
has "it names the session link" "body: line 5 holds a session link"
has "it names the other generated-by line" "body: line 3 is another generated-by line"

body "<!-- claude-projects-attribution: {\"github_login\":\"someone\"} -->
_Requested by **someone** · [project thread](https://claude.ai/code/project/01FAKEproject)_

Adds the check.

---
$footer"
want "a project link in the header" 1
has "it names the project link" "body: line 2 holds a project link"

body "Adds the check.

Claude-Session: https://example.invalid/x

---
$footer"
want "a Claude-Session line" 1
has "it names it" "body: line 3 is a Claude-Session: line"

body "Adds the check.


---
$footer"
want "two blank lines above the footer" 1
has "it says so" "body: more than one blank line, or nothing, comes before the footer's ---"

body "Adds the check.
---
$footer"
want "no blank line above the footer" 1
has "it says so" "body: the line above the footer's --- is not blank"

body "Adds the check.

$footer"
want "no --- above the footer" 1
has "it says so" "body: the line above the footer is not ---"
hasnt "it gives that one reason" "is not blank"

body "Adds the check.

---
_Generated by [Claude Code](https://claude.com/claude-code)_"
want "the footer with another URL" 1
has "it says the last line is not the footer" "body: the last line is not the footer"

fresh
put run/Main.lean 'def main : IO Unit := IO.println "ok"'
commit "CLI example"
body 'Closes #123

Run `lake --dir run exe mitos-run`. It printed ok. A missing executable failed.

---
_Generated by Codex_'
want "a CLI change with no task, log or review form" 0

echo "pre-pr-check.test.sh: $passed ok, $failed failed"
[ "$failed" -eq 0 ]
