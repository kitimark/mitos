#!/bin/bash
M=/home/user/mitos/.claude/worktrees/agent-a72b5e6b47db9edf2/cli/.lake/build/bin/mitos
# fake.sh <name> <toml-file> <lines-file> <ask args...>: run the real mitos with a `go` whose reader prints these lines
S=/tmp/claude-0/s/454364024775/scratchpad/ask; n=$1; toml=$2; L=$3; shift 3
rm -rf $S/p-$n $S/b-$n $S/c-$n; mkdir -p $S/p-$n $S/b-$n
printf '#!/bin/sh\n[ "$1" = build ] || exit 0\nprintf "#!/bin/sh\\ncat %s\\n" > reader; chmod +x reader\n' "$S/$L" > $S/b-$n/go; chmod +x $S/b-$n/go
cd $S/p-$n; git init -q; echo module x > go.mod; cp $S/$toml mitos.toml; git add -A; git -c user.name=t -c user.email=t@e commit -qm t
PATH=$S/b-$n:$PATH XDG_CACHE_HOME=$S/c-$n $M "$@"; echo "exit $?"
