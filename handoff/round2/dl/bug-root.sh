# mitos uses loses a call through an interface if the module is at the root and its path ends with a word that has a dot.
# Usage: bash bug-root.sh <mitos> <new folder>
M=$1; mkdir -p "$2"; cd "$2"
for m in 'module example.com/nats' 'module example.com/nats.go' 'module	example.com/nats' 'module example.com/nats/v2'; do
  i=$((i+1)); mkdir $i; cd $i; git init -q .
  printf '%s\n\ngo 1.24\n' "$m" > go.mod; printf 'use = ["grpc"]\n' > mitos.toml
  printf 'package nats\n\ntype Conn struct{}\n\nfunc (Conn) Close() {}\n\ntype Closer interface{ Close() }\n\nfunc Stop(c Closer) { c.Close() }\n\nfunc Run() { Stop(Conn{}) }\n' > a.go
  git add -A; git -c user.name=a -c user.email=a@b commit -qm a
  echo "--- $m"; "$M" uses Conn.Close; echo "exit $?"; cd ..
done
