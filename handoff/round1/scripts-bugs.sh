#!/bin/bash
# usage: scripts-bugs.sh <mitos> <empty folder>. Each block shows a wrong answer at ab4599a4. Needs lean, go, git and python3.
M=$1; T=$2; export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_SYSTEM=/dev/null XDG_CACHE_HOME=$T/cache
new() { rm -rf "$T/p"; mkdir -p "$T/p"; cd "$T/p" || exit; git init -q -b main; git config user.name t; git config user.email t@e.invalid; echo; echo "== $1"; }
save() { git add -A; git commit -qm x; }
second() { python3 -c 'import time; t = time.time(); time.sleep(1 - t % 1 + 0.02)'; }
new "1a false PASSED: an edit of the same size in the second of the last git add"
printf 'exit 0\n' > c.sh; save; sleep 1.1; $M run "bash c.sh" > /dev/null; second; touch c.sh; git add -A; printf 'exit 1\n' > c.sh; sleep 1.2
$M run "bash c.sh"; echo "mitos exit $?"; bash c.sh; echo "true exit $?"
new "1b false COMPLETE of ask, for the same reason: main calls bbb"
printf 'module x\n\ngo 1.21\n' > go.mod; printf 'package main\n\nfunc aaa() {}\nfunc bbb() {}\nfunc main() { aaa() }\n' > main.go; printf 'use = ["grpc"]\n' > mitos.toml
save; sleep 1.1; $M ask x.main > /dev/null; second; touch main.go; git add -A; printf 'package main\n\nfunc aaa() {}\nfunc bbb() {}\nfunc main() { bbb() }\n' > main.go; sleep 1.2; $M ask x.main
new "2 false PASSED: a command of two lines counts as a pass of its first line"
printf 'exit 7\n' > bad.sh; save; $M run $'bash bad.sh\ntrue' > /dev/null; $M run 'bash bad.sh'; echo "mitos exit $?"
new "3 --before with a base that does not exist takes HEAD, so the change counts as not there"
echo a > a.txt; save; git switch -qc work; echo b > a.txt; save
$M run --before 'grep -q a a.txt' --base mian | sed -n '1,2p;5p'; $M run --before 'grep -q a a.txt' --base main | tail -1
new "4 --before in a copy that an earlier command changed"
echo a > a.txt; save; echo z > z.txt; $M run --before 'echo broken > a.txt' --wait 0 > /dev/null; sleep 2; $M run --before 'grep -q "^a$" a.txt' | sed -n '1,2p;5p'
new "5 old pass although an ignored file changed (the same goes for files in a submodule)"
echo local.txt > .gitignore; echo ok > local.txt; save; $M run 'grep -q ok local.txt' > /dev/null; echo bad > local.txt; $M run 'grep -q ok local.txt'; echo "mitos exit $?"
new "6 checks: COMPLETE although CI runs something that nobody can read. The first line is the control"
mkdir -p .github/workflows ci; echo leanprover/lean4:v4.37.1 > lean-toolchain; echo 'def a := 1' > A.lean; echo 'echo z' > ci/z.sh; echo 'import os; os.system("lake test")' > ci/x.py
printf 'name = "a"\ndefaultTargets = ["A"]\n[[lean_lib]]\nname = "A"\n' > lakefile.toml; printf '[[check]]\nrun = "lake build"\nreads = ["ci/x.sh", "ci/x.py"]\n' > mitos.toml; echo echo > ci/x.sh; save
step() { printf 'jobs:\n  a:\n    steps:\n    - run: lake build\n    - %s\n' "$1" > .github/workflows/ci.yml; printf '%-32s %s\n' "$1" "$($M checks A.lean | head -1)"; }
script() { printf '%s\n' "$1" > ci/x.sh; bash -n ci/x.sh || echo "not valid"; step 'run: ci/x.sh' > "$T/out"; printf '%-32s %s\n' "${1//$'\n'/; }" "$(tail -c +34 "$T/out")"; }
step 'run: $X run'; step 'run: ci/$X.sh'; step 'run: timeout 60 $X run'; step 'run: env -i $X run'; step 'run: `$X run`'; step '{ run: ci/z.sh }'; step '"run": ci/z.sh'; step 'run: python3 ci/x.py'
script $'a=${b#"{"}\n$X run'; script $'a=$\'it\\\'s\'\n$X run'; script $'a=$((b; c) | d)\n$X run'; script $'cat <<E\n$($X run)\nE'; script $'bash <<E\n$X run\nE'; script 'echo $(case a in a) $X run ;; esac)'; script 'function f { $X run; }'
