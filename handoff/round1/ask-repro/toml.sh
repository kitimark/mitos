M=/home/user/mitos/.claude/worktrees/agent-a72b5e6b47db9edf2/cli/.lake/build/bin/mitos
rm -rf toml; mkdir toml; cd toml; git init -q
W='[[wire]]
from = "job"
follow = "starts"
to = "job"
'
L='
[[link]]
rel = "starts"
from = "nightly"
to = "backup"
'
t(){ echo "== $1"; printf '%s' "$2" > mitos.toml; shift 2; $M "$@"; echo "exit $?"; }
t "[link] single, ignored; go reader vouches uses" "use = [\"grpc\"]
[link]
rel = \"uses\"
from = \"x.main\"
to = \"backup\"
" ask main
t "back as text" "$(echo "$W" | sed 's/^to = "job"/to = "job"\nback = "true"/')
$L" ask nightly
t "never with a number" "$W$L
[[rule]]
says = \"s\"
from = \"nightly\"
never = [\"nightly\", 5]
" rules
t "never as an array of one table" "$W$L
[[rule]]
says = \"s\"
from = \"backup\"
never = [\"nightly\", [\"backup\"]]
" rules
t "rule as single table next to nothing" "$W$L
[rule]
says = \"s\"
from = \"nightly\"
never = [\"backup\"]
" rules
t "complete with number" "complete = [3]
$W$L" ask nightly
t "links inline with a slip" "link = [{rel = \"starts\", from = \"nightly\", to = \"backup\"}, \"x\"]
$W" ask nightly
t "at = number" "$W$L
at = 7" ask nightly
