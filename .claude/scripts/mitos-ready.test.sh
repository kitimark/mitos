#!/usr/bin/env bash
# Tests mitos-ready.sh in small repositories with a made-up mitos, Lean and network.
set -u
script="$(cd "$(dirname "$0")" && pwd)/mitos-ready.sh"
command -v flock > /dev/null || { echo "skipped: no flock here"; exit 0; }
failed=0
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# What the script may find, without the mitos and the Lean of this machine.
mkdir "$work/bin"
for t in bash git flock setsid nice tar mkdir mv rm cat sed grep dirname touch sleep chmod ls wc; do ln -s "$(PATH=/usr/bin:/bin:$PATH; command -v "$t")" "$work/bin/$t"; done
printf '#!/bin/bash\n[ ! -e "$HOME/offline" ]\n' > "$work/bin/curl"
chmod +x "$work/bin/curl"

new() {  # a repository and a home of its own
  r=$work/$1 h=$work/$1-home
  mkdir -p "$r/.claude/scripts" "$r/cli" "$r/.github/scripts" "$h"
  cp "$script" "$r/.claude/scripts/"
  cat > "$r/cli/get.sh" <<'X'
echo get >> "$HOME/calls"
mkdir -p "$HOME/.local/bin"
printf '#!/bin/bash\necho "mitos $*" >> "$HOME/calls"\n' > "$HOME/.local/bin/mitos"
chmod +x "$HOME/.local/bin/mitos"
X
  cat > "$r/.github/scripts/install-elan.sh" <<'X'
echo elan >> "$HOME/calls"
mkdir -p "$HOME/.elan/bin"
cat > "$HOME/.elan/bin/lake" <<'Y'
#!/bin/bash
echo "lake $3" >> "$HOME/calls"
while [ -e "$HOME/slow" ]; do sleep 0.05; done
[ ! -e "$HOME/broken" ] || exit 1
mkdir -p "$2/.lake/build"; echo copy > "$2/.lake/build/who"
Y
chmod +x "$HOME/.elan/bin/lake"
X
  echo .lake/ > "$r/.gitignore"
  git -C "$r" init -q
  git -C "$r" add -A
  git -C "$r" -c user.name=t -c user.email=t@example.com commit -qm t
}
run() { out=$(cd / && env -i PATH="$work/bin" HOME="$h" ${env:-} bash "$r/.claude/scripts/mitos-ready.sh" "$@" 2>&1); code=$?; }
is() {  # <what> <wanted code> <wanted words>
  if [ "$code" -eq "$2" ] && grep -qF -- "$3" <<< "$out"; then echo "ok    $1"; else echo "FAIL  $1: got $code: $out"; failed=1; fi
}
same() { if [ "$2" = "$3" ]; then echo "ok    $1"; else echo "FAIL  $1: wanted '$3', got '$2'"; failed=1; fi; }
calls() { grep -c "^$1" "$h/calls" 2> /dev/null; }

new plain
touch "$h/slow"
run; is "the first call does not wait" 0 "in the background"
run; is "a second call does not either" 0 "in the background"
rm "$h/slow"
run wait; is "wait says that it is ready" 0 "mitos is ready"
same "the build came once" "$(calls lake)" 1
same "mitos came once" "$(calls get)" 1
same "the reader is built, and the build is read" "$(calls "mitos uses")" 2
same "the build is in its place" "$(cat "$r/cli/.lake/build/who")" copy
same "nothing is left" "$(git -C "$r" status --porcelain; ls "$r/.git/mitos-ready")" "$(printf 'lock\nlog')"
run; is "a later call says it at once" 0 "mitos is ready"
same "and does nothing" "$(calls lake)$(calls get)" 11
env="CLAUDE_ENV_FILE=$h/env" run; grep -q elan "$h/env"; same "a hook gets PATH" $? 0

new offline
touch "$h/offline"
run; is "no network" 0 "does not answer"
same "in one line" "$(wc -l <<< "$out")" 1
run wait; is "no network, and wait" 1 "does not answer"
rm "$h/offline"
run wait; is "the network is back" 0 "mitos is ready"

new broken
touch "$h/broken"
run wait; is "a build that fails" 1 "the build of cli/ failed"
run; is "it never fails a session" 0 "mitos"
rm "$h/broken"
run wait; run wait; is "the next try" 0 "mitos is ready"

new first
touch "$h/slow"
run
for _ in {1..200}; do [ "$(calls lake)" != 1 ] || break; sleep 0.05; done
mkdir -p "$r/cli/.lake/build"; echo agent > "$r/cli/.lake/build/who"
rm "$h/slow"
run wait; is "somebody else built meanwhile" 0 "mitos is ready"
same "and that build stays" "$(cat "$r/cli/.lake/build/who")" agent

exit "$failed"
