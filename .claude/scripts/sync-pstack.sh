#!/usr/bin/env bash
# sync-pstack.sh [<commit>]
#
# Replaces .claude/skills/pstack with upstream's harness/pstack/claude-code at <commit>, a full
# 40-character id (default: the tip of upstream main), and rewrites .claude/skills/pstack/PIN.md.
# Then it refreshes the copies under .agents: it deletes .agents/skills/<name> and
# .agents/agents/<name> for each skill and agent that upstream dropped, and runs
# `agents-skills.py sync`, which copies each vendored skill and agent there. It prints the files
# that changed.
# It copies upstream's bytes and executable bits as they are. It never merges or edits a vendored
# file: a change that mitos needs goes in a mitos-owned skill or agent instead.
set -euo pipefail
export LC_ALL=C
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"
repository=https://github.com/cursor/plugins
source_path=harness/pstack/claude-code
dest=.claude/skills/pstack
pin=$dest/PIN.md

die() { printf 'sync-pstack: %s\n' "$*" >&2; exit 1; }
[ "$#" -le 1 ] || { echo 'usage: sync-pstack.sh [<commit>]' >&2; exit 2; }
want=${1:-main}
[[ $want =~ ^([0-9a-f]{40}|main)$ ]] || die "name a full 40-character commit, or main"
[ ! -L .claude/skills ] && [ ! -L "$dest" ] || die "$dest is linked"

work=$(mktemp -d) || die 'cannot create a temporary directory'
trap 'rm -rf "$work"' EXIT
git init --bare -q "$work/upstream"
git -C "$work/upstream" fetch -q --no-tags --depth=1 "$repository" "$want" || die "cannot fetch $want from $repository"
commit=$(git -C "$work/upstream" rev-parse --verify -q 'FETCH_HEAD^{commit}') || die "$want is not a commit"
tree=$(git -C "$work/upstream" rev-parse --verify -q "$commit:$source_path") || die "$commit has no $source_path"
git -C "$work/upstream" ls-tree -r "$tree" > "$work/tree"
odd=$(awk -F'\t' '{ split($1, a, " "); if (a[1] != "100644" && a[1] != "100755") { print $2; exit } }' "$work/tree")
[ -z "$odd" ] || die "upstream $odd is a symlink or a submodule, which this copy cannot hold"
odd=$(cut -f2 "$work/tree" | grep -v '^[A-Za-z0-9._/@+-]*$' | head -n 1) || true
[ -z "$odd" ] || die "upstream path $odd has a character check-pstack.sh does not compare"
cut -f2 "$work/tree" | grep -qx PIN.md && die "upstream $source_path has its own PIN.md"
version=$(git -C "$work/upstream" cat-file blob "$tree:plugin.json" | sed -n 's/^  "version": "\([^"]*\)",*$/\1/p')
[[ $version =~ ^[0-9A-Za-z.+-]+$ ]] || die "cannot read the version in $source_path/plugin.json"

mkdir "$work/new"
git -C "$work/upstream" archive --format=tar "$tree" | tar -x -C "$work/new"
names() { [ -d "$1" ] && find "$1" -mindepth 1 -maxdepth 1 "${@:2}" -printf '%f\n' | sort; true; }
names "$dest/skills" -type d > "$work/old-skills"
names "$dest/agents" -type f -name '*.md' > "$work/old-agents"
names "$work/new/skills" -type d > "$work/new-skills"
names "$work/new/agents" -type f -name '*.md' > "$work/new-agents"
tail -n +2 .agents/scripts/agents-roster.tsv | cut -f1 | sort > "$work/mitos-skills"
clash=$(comm -12 "$work/new-skills" "$work/mitos-skills" | head -n 1)
[ -z "$clash" ] || die "upstream adds skill $clash, which a mitos skill already names; rename the mitos skill first"
for agent in $(comm -13 "$work/old-agents" "$work/new-agents"); do
  [ ! -e ".agents/agents/$agent" ] || die "upstream adds agent $agent, which .agents/agents already holds; rename the mitos agent first"
done
rm -rf "$dest"
mkdir -p "$dest"
cp -a "$work/new/." "$dest/"
for skill in $(comm -23 "$work/old-skills" "$work/new-skills"); do rm -rf ".agents/skills/$skill"; done
for agent in $(comm -23 "$work/old-agents" "$work/new-agents"); do rm -f ".agents/agents/$agent"; done
cat > "$pin" <<PIN
# pstack pin

\`.claude/scripts/sync-pstack.sh\` wrote this file and every other file in this folder, a copy of
\`$source_path\` from upstream. \`.claude/scripts/check-pstack.sh\` fails when one of those
files differs from upstream by a byte. Never edit a file here by hand. To move the pin, run the
sync script with the new commit. A change mitos needs goes in a mitos-owned skill or agent.

repository: $repository
commit: $commit
version: $version
copy: $source_path $tree $dest
PIN

python3 .agents/scripts/agents-skills.py sync || die 'agents-skills.py sync failed; fix the faults above, then rerun'
printf 'sync-pstack: %s at %s (pstack %s)\n' "$source_path" "$commit" "$version"
git status --short --untracked-files=all -- "$dest" .agents
