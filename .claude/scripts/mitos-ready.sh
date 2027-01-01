#!/usr/bin/env bash
# Gets this checkout ready for questions to mitos about cli/: the last published mitos, Lean, and a build of cli/.
# All of it runs in the background at low priority. settings.json starts it with each session in the cloud.
#
#   mitos-ready.sh         start what is missing, and say what is ready. Always ends with 0
#   mitos-ready.sh wait    the same, then wait up to 9 minutes. Ends with 1 if it is not ready then
#
# The build is made in a copy of the last commit and moved into place when it is whole. So a `lake build` that somebody runs
# in cli/ meanwhile never shares a folder with it. If that one was first, its build stays and the copy is thrown away.
set -u
root=$(cd "$(dirname "$0")/../.." && pwd)
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
# The libraries, the tests and the program. mitos leaves an answer open if a file that can use the name is not built.
targets=(Mitos Cli Coverage CliTest +Main)
me=.claude/scripts/mitos-ready.sh

has() { command -v "$1" > /dev/null 2>&1; }
ready() { has mitos && has lake && [ -d "$root/cli/.lake/build" ] && [ ! -e "$dir/step" ]; }

work() {
  cd "$root" || return 1
  echo "the download of mitos" > "$dir/step"
  has mitos || bash cli/get.sh || return 1
  echo "the download of Lean" > "$dir/step"
  has lake || bash .github/scripts/install-elan.sh || return 1
  echo "the build of cli/" > "$dir/step"
  if [ ! -d cli/.lake/build ]; then
    rm -rf "$dir/copy" && mkdir -p "$dir/copy" cli/.lake || return 1
    git archive HEAD cli | tar -x -C "$dir/copy" || return 1
    # The first question on a machine builds the reader of mitos for Lean. It needs no build of cli/, so it goes beside it.
    mitos uses Cli.Wired --use lean > /dev/null &
    lake --dir "$dir/copy/cli" build "${targets[@]}" || return 1
    wait
    # One rename. It fails if a build is there by now, and then that one stays.
    mv -T "$dir/copy/cli/.lake/build" cli/.lake/build || [ -d cli/.lake/build ] || return 1
    rm -rf "$dir/copy"
  fi
  # mitos reads a build once. This is no test, so the work goes on also if the name is gone one day.
  echo "the first question" > "$dir/step"
  mitos uses Cli.Wired --use lean > /dev/null
  rm -f "$dir/step"
}

say() {
  if ready; then
    echo "mitos is ready for cli/: \`mitos uses <name>\` before you change a definition. Other packages are not built by this. \`mitos show\` needs no build."
    echo "If an answer says \`not built\` or \`changed\`: lake --dir cli build ${targets[*]}"
  elif [ "$1" = busy ]; then
    echo "mitos: getting ready for cli/ in the background, about 2 minutes. Now: $(cat "$dir/step" 2> /dev/null || echo "the start")."
    echo "To wait for it: $me wait"
  else
    echo "mitos is not ready: $(cat "$dir/step" 2> /dev/null || echo "the start") failed. The log is $dir/log. To try again: $me wait"
  fi
}

mode=${1:-start}
case $mode in start | wait | work) ;; *) echo "usage: $me [wait]" >&2; exit 2 ;; esac
stop() { echo "mitos is not ready: $1"; [ "$mode" != wait ]; exit; }
git=$(git -C "$root" rev-parse --absolute-git-dir 2> /dev/null) && has flock || stop "$me needs Git and flock."
dir=$git/mitos-ready
mkdir -p "$dir" || stop "no folder $dir."
if [ "$mode" = work ]; then
  # Linux shares the processor between sessions first, and `nice` counts only inside of one. This lowers the whole session.
  { echo 19 > /proc/self/autogroup; } 2> /dev/null
  work; exit
fi
# A hook sets PATH for the commands of its session with this file.
if [ -n "${CLAUDE_ENV_FILE:-}" ]; then echo 'export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"' >> "$CLAUDE_ENV_FILE"; fi

# The work in the background holds the lock, so a second call starts nothing. The lock goes when the work ends, also if it is killed.
state=busy
exec 9> "$dir/lock"
if flock -n 9; then
  # A proxy can refuse this address and let the downloads pass, so each answer counts.
  if ready; then state=over
  elif ! { has mitos && has lake; } && ! curl -sI --max-time 3 -o /dev/null https://github.com; then
    stop "github.com does not answer. To try again: $me"
  else
    echo "the start" > "$dir/step"
    setsid nice -n 19 bash "$0" work < /dev/null > "$dir/log" 2>&1 &
  fi
fi
exec 9>&-
if [ "$mode" = wait ] && [ "$state" = busy ]; then
  exec 9> "$dir/lock"
  if flock -w 540 9; then state=over; fi
fi
say "$state"
[ "$mode" != wait ] || ready
