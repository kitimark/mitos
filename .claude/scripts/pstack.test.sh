#!/usr/bin/env bash
set -euo pipefail
unset EVENT_NAME BASE_SHA HEAD_SHA BEFORE_SHA
here=$(cd "$(dirname "$0")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
fail() { printf 'FAIL %s\n' "$*" >&2; exit 1; }
export GIT_CONFIG_GLOBAL="$work/gitconfig" GIT_CONFIG_NOSYSTEM=1 GIT_AUTHOR_NAME=pstack-test \
  GIT_AUTHOR_EMAIL=pstack-test@invalid GIT_COMMITTER_NAME=pstack-test GIT_COMMITTER_EMAIL=pstack-test@invalid
git config --file "$GIT_CONFIG_GLOBAL" "url.file://$work/upstream.insteadOf" https://github.com/cursor/plugins
git config --file "$GIT_CONFIG_GLOBAL" init.defaultBranch main

up=$work/upstream
h=$up/harness/pstack/claude-code
mkdir -p "$h/.claude-plugin" "$h/skills/alpha/scripts" "$h/agents" "$up/pstack"
printf '{\n  "name": "pstack",\n  "version": "1.0.0",\n  "license": "MIT"\n}\n' > "$h/plugin.json"
cp "$h/plugin.json" "$h/.claude-plugin/plugin.json"
printf -- '---\nname: alpha\ndisable-model-invocation: true\n---\n\nAlpha.\n' > "$h/skills/alpha/SKILL.md"
printf '#!/usr/bin/env bash\necho alpha\n' > "$h/skills/alpha/scripts/run.sh"
chmod +x "$h/skills/alpha/scripts/run.sh"
printf -- '---\nname: helper\n---\n' > "$h/agents/helper.md"
printf 'outside the copy\n' > "$up/pstack/README.md"
git -C "$up" init -q
git -C "$up" config uploadpack.allowAnySHA1InWant true
git -C "$up" config uploadpack.allowFilter true
git -C "$up" add -A
git -C "$up" commit -qm one
one=$(git -C "$up" rev-parse HEAD)
printf 'Alpha, changed.\n' >> "$h/skills/alpha/SKILL.md"
mkdir -p "$h/skills/beta"
printf -- '---\nname: beta\n---\n' > "$h/skills/beta/SKILL.md"
git -C "$up" rm -q "$h/agents/helper.md"
sed -i 's/"1.0.0"/"1.1.0"/' "$h/plugin.json" "$h/.claude-plugin/plugin.json"
git -C "$up" add -A
git -C "$up" commit -qm two
two=$(git -C "$up" rev-parse HEAD)
mkdir -p "$h/agents"
printf -- '---\nname: gamma\n---\n' > "$h/agents/gamma.md"
git -C "$up" add -A
git -C "$up" commit -qm three
three=$(git -C "$up" rev-parse HEAD)

clean=$work/clean
mkdir -p "$clean/.claude/scripts" "$clean/.agents/scripts" "$clean/.agents/skills/kitimark-mode"
cp "$here/.claude/scripts/sync-pstack.sh" "$here/.claude/scripts/check-pstack.sh" "$clean/.claude/scripts/"
cp "$here/.agents/scripts/agents-skills.py" "$clean/.agents/scripts/"
printf 'name\tclass\tsource\tinvocation\tcursor\tcursor_sha256\tclaude_sha256\nkitimark-mode\trewrite\tnone\tnamed\tkept\t-\t-\n' \
  > "$clean/.agents/scripts/agents-roster.tsv"
merge='Follow docs/process.md and AGENTS.md over shipping.md, autopilot-full.md, autopilot-stack.md, babysit.md and pause-safely.md. Never add the label spec-approved. The owner merges, and agents never post a merge command.'
printf -- '---\nname: kitimark-mode\ndescription: The fixture rules.\n---\n\n%s\n' "$merge" \
  > "$clean/.agents/skills/kitimark-mode/SKILL.md"
for name in mitos-poteto-mode mitos-pstack; do
  mkdir -p "$clean/.agents/skills/$name/agents"
  printf -- '---\nname: %s\ndescription: The fixture wrapper.\ndisable-model-invocation: true\n---\n\n%s\n' "$name" "$merge" \
    > "$clean/.agents/skills/$name/SKILL.md"
  printf 'policy:\n  allow_implicit_invocation: false\n' > "$clean/.agents/skills/$name/agents/openai.yaml"
  printf '%s\trewrite\tnone\texplicit\tkept\t-\t-\n' "$name" >> "$clean/.agents/scripts/agents-roster.tsv"
done
mkdir -p "$clean/.agents/skills/mitos-poteto-mode/playbooks"
printf '%s\n' "$merge" > "$clean/.agents/skills/mitos-poteto-mode/worker.md"
printf '%s\n' "$merge" > "$clean/.agents/skills/mitos-poteto-mode/playbooks/orchestrate.md"
git -C "$clean" init -q
git -C "$clean" add -A
git -C "$clean" commit -qm base

run() {
  local expected=$1 message=$2 status=0
  shift 2
  "$@" > "$work/out" 2>&1 || status=$?
  [ "$status" -eq "$expected" ] || { cat "$work/out" >&2; fail "$* exited $status, wanted $expected"; }
  grep -Fq -- "$message" "$work/out" || { cat "$work/out" >&2; fail "$* did not print $message"; }
}
sync=.claude/scripts/sync-pstack.sh
check=.claude/scripts/check-pstack.sh
pin=.claude/skills/pstack/PIN.md
v=.claude/skills/pstack

cd "$clean"
run 2 usage "$sync" a b
run 1 'full 40-character commit' "$sync" "${one:0:12}"
run 1 'cannot fetch' "$sync" 1111111111111111111111111111111111111111
run 0 "?? $v/skills/alpha/scripts/run.sh" "$sync" "$one"
grep -qx "commit: $one" "$pin" || fail 'PIN.md does not name the commit'
grep -qx 'version: 1.0.0' "$pin" || fail 'PIN.md does not name the version'
[ -x "$v/skills/alpha/scripts/run.sh" ] && [ ! -x "$v/skills/alpha/SKILL.md" ] || fail 'executable bits differ from upstream'
[ ! -e "$v/README.md" ] && [ ! -e .claude/skills/README.md ] || fail 'the sync copied a file outside the subtree'
cmp -s "$v/skills/alpha/SKILL.md" .agents/skills/alpha/SKILL.md && [ -x .agents/skills/alpha/scripts/run.sh ] \
  || fail 'the sync did not copy the vendored skill to .agents'
[ "$(cat .agents/skills/alpha/agents/openai.yaml)" = $'policy:\n  allow_implicit_invocation: false' ] \
  || fail 'the explicit vendored skill has no canonical policy'
cmp -s "$v/agents/helper.md" .agents/agents/helper.md || fail 'the sync did not copy the vendored agent to .agents'
python3 .agents/scripts/agents-skills.py check > "$work/out" || { cat "$work/out" >&2; fail 'agents-skills.py check fails after the sync'; }
run 0 '5 files in .claude/skills/pstack equal' "$check"
git add -A
git commit -qm 'pin one'
cp -a "$clean" "$work/pinned"

reset() { cd "$work"; rm -rf "$work/case"; cp -a "$work/pinned" "$work/case"; cd "$work/case"; }
reset
printf 'x' >> "$v/skills/alpha/SKILL.md"
run 1 "differs from upstream: $v/skills/alpha/SKILL.md" "$check"
reset
printf 'A' | dd of="$v/agents/helper.md" bs=1 seek=4 count=1 conv=notrunc status=none
run 1 "differs from upstream: $v/agents/helper.md" "$check"
reset
printf 'extra\n' > "$v/skills/alpha/extra.md"
run 1 "differs from upstream: $v/skills/alpha/extra.md" "$check"
reset
printf 'x\n' > "$v/skills/alpha/PIN.md"
run 1 "differs from upstream: $v/skills/alpha/PIN.md" "$check"
reset
printf '*.md text\n' > .gitattributes
sed -i 's/$/\r/' "$v/skills/alpha/SKILL.md"
run 1 "differs from upstream: $v/skills/alpha/SKILL.md" "$check"
reset
rm "$v/.claude-plugin/plugin.json"
run 1 "differs from upstream: $v/.claude-plugin/plugin.json" "$check"
reset
chmod -x "$v/skills/alpha/scripts/run.sh"
run 1 "differs from upstream: $v/skills/alpha/scripts/run.sh" "$check"
reset
chmod +x "$v/skills/alpha/SKILL.md"
run 1 "differs from upstream: $v/skills/alpha/SKILL.md" "$check"
reset
ln -s SKILL.md "$v/skills/alpha/link.md"
run 1 'is not a regular file' "$check"
reset
sed -i 's/^version: .*/version: 9.9.9/' "$pin"
run 1 'names version 9.9.9' "$check"
reset
sed -i "s/^commit: .*/commit: $two/" "$pin"
run 1 'but upstream harness/pstack/claude-code is' "$check"
reset
sed -i 's|^repository: .*|repository: https://github.com/example/plugins|' "$pin"
run 1 'must name repository' "$check"
reset
sed -i "s|^copy: \(.*\) .claude/skills/pstack$|copy: \1 .claude/skills/other|" "$pin"
run 1 'must say copy' "$check"
reset
sed -i 's|^copy: \(.*\)$|copy: \1-old|' "$pin"
run 1 'must say copy' "$check"
reset
line=$(grep '^version: ' "$pin")
printf '%s\n' "$line" >> "$pin"
run 1 'each field once' "$check"
reset
rm "$pin"
run 1 'PIN.md is missing' "$check"
reset
mv .claude/skills "$work/skills-elsewhere"
ln -s "$work/skills-elsewhere" .claude/skills
run 1 'is missing or linked' "$check"
reset
rm -rf "$work/skills-elsewhere"
mv "$v" "$work/pstack-elsewhere"
ln -s "$work/pstack-elsewhere" "$v"
run 1 'is missing or linked' "$check"
reset
run 2 usage "$check" --all

reset
printf 'x' >> "$v/skills/alpha/SKILL.md"
git commit -qam 'hand edit'
head=$(git rev-parse HEAD)
EVENT_NAME=pull_request BASE_SHA=$(git rev-parse HEAD~) HEAD_SHA=$head \
  run 1 "differs from upstream: $v/skills/alpha/SKILL.md" "$check" --if-changed
EVENT_NAME=push BEFORE_SHA=2222222222222222222222222222222222222222 HEAD_SHA=$head \
  run 2 'cannot compare vendored changes' "$check" --if-changed
printf 'other\n' > notes.md
git add notes.md
git commit -qm 'outside the copy'
EVENT_NAME=pull_request BASE_SHA=$head HEAD_SHA=$(git rev-parse HEAD) run 0 'unchanged; no upstream fetch' "$check" --if-changed
EVENT_NAME=push BEFORE_SHA=$head HEAD_SHA=$(git rev-parse HEAD) run 0 'unchanged; no upstream fetch' "$check" --if-changed
EVENT_NAME=workflow_dispatch HEAD_SHA=$(git rev-parse HEAD) run 1 'differs from upstream' "$check" --if-changed
EVENT_NAME=schedule HEAD_SHA=$(git rev-parse HEAD) run 2 'invalid event' "$check" --if-changed
EVENT_NAME=pull_request HEAD_SHA=$(git rev-parse HEAD) run 2 'invalid base' "$check" --if-changed

reset
run 0 "M $v/skills/alpha/SKILL.md" "$sync" "$two"
for line in "D $v/agents/helper.md" "?? $v/skills/beta/SKILL.md" "M .agents/skills/alpha/SKILL.md" \
  "D .agents/agents/helper.md" "?? .agents/skills/beta/SKILL.md"; do
  grep -Fq -- "$line" "$work/out" || { cat "$work/out" >&2; fail "the sync did not list $line"; }
done
[ ! -e .agents/skills/beta/agents/openai.yaml ] || fail 'the open vendored skill got a policy'
grep -qx 'version: 1.1.0' "$pin" || fail 'PIN.md kept the old version'
run 0 "5 files in .claude/skills/pstack equal harness/pstack/claude-code at $two" "$check"
reset
run 0 "$three" "$sync"
reset
printf 'beta\tmirror\tclaude\texplicit\tvendored\t-\t-\n' >> .agents/scripts/agents-roster.tsv
run 1 'upstream adds skill beta, which a mitos skill already names' "$sync" "$two"
git diff --quiet -- "$v" || fail 'a refused sync changed the vendored folder'
reset
printf 'mitos agent\n' > .agents/agents/gamma.md
run 1 'upstream adds agent gamma.md' "$sync" "$three"
git diff --quiet -- "$v" || fail 'a refused sync changed the vendored folder'

cd "$up"
ln -s SKILL.md "$h/skills/alpha/link.md"
git add -A
git commit -qm symlink
linked=$(git rev-parse HEAD)
reset
run 1 'is a symlink or a submodule' "$sync" "$linked"
sed -i "s/^commit: .*/commit: $linked/" "$pin"
sed -i "s/^copy: harness\/pstack\/claude-code [0-9a-f]* /copy: harness\/pstack\/claude-code $(git -C "$up" rev-parse "$linked:harness/pstack/claude-code") /" "$pin"
sed -i 's/^version: .*/version: 1.1.0/' "$pin"
run 1 'is a symlink or a submodule' "$check"

echo 'pstack.test.sh: sync-pstack.sh and check-pstack.sh pass every case'
