# ext.sh: an extension (a shell script) next to a fake go
M=/home/user/mitos/.claude/worktrees/agent-a72b5e6b47db9edf2/cli/.lake/build/bin/mitos
S=$PWD
R(){ for r in "${@:2}"; do echo "{\"unit\":\"$1\",\"rel\":\"$r\",\"read\":true}"; done; }
run(){ N=${4:-ext}
n=$1; rm -rf $S/e-$n; mkdir -p $S/e-$n/bin $S/e-$n/p/ext/.lake/build/bin; cd $S/e-$n
echo "$2" > reader.txt; echo "$3" > ext.txt
printf '#!/bin/sh\n[ "$1" = build ] || exit 0\nprintf "#!/bin/sh\\ncat %s\\n" > reader; chmod +x reader\n' "$PWD/reader.txt" > bin/go
printf '#!/bin/sh\nexit 0\n' > bin/lake; chmod +x bin/*
cat > p/ext/.lake/build/bin/extension <<E
#!/bin/sh
if [ "\$1" = wants ]; then echo '{"name":"$N","files":[],"calls":["bus.Publish"],"rels":["publishes"],"newCode":false}'; else cat $PWD/ext.txt; fi
E
chmod +x p/ext/.lake/build/bin/extension
cd p; git init -q; echo module x > go.mod; echo .lake/ > .gitignore; echo > ext/lakefile.toml
printf 'extensions = ["ext"]\nuse = ["grpc"]\n[[wire]]\nfrom = "code"\nfollow = "publishes"\nto = "topic"\n' > mitos.toml
git add -A; git -c user.name=t -c user.email=t@e commit -qm t
echo "== $n"; PATH=$S/e-$n/bin:$PATH XDG_CACHE_HOME=$S/e-$n/c $M ask p.main 2>&1 | grep -v building; }
base="$(echo '{"unit":"u","rel":"uses","from":"p.main","to":"p.f","at":"a.go:1"}'; R u uses can-be sends serves)"
E="$(R ext publishes)"
run good "$base" "$E"
run lostcall-as-asked "$base
{\"unit\":\"u\",\"call\":true,\"hole\":\"cannot follow\",\"to\":\"bus.Publish\"}" "$E"
run lostcall-whole-name "$base
{\"unit\":\"u\",\"call\":true,\"hole\":\"cannot follow\",\"to\":\"a/bus.Publish\"}" "$E"
run lostcall-why-not-text "$base
{\"unit\":\"u\",\"call\":true,\"hole\":{\"why\":\"x\"},\"to\":\"bus.Publish\"}" "$E"
run call-without-to "$base
{\"unit\":\"u\",\"call\":true,\"from\":\"p.main\"}" "$E"
run ext-says-nothing "$base" ""
run ext-other-unit "$base" "$(R other publishes)"
G='{"group":"g","in":["a.go"]}
{"unit":"u","rel":"uses","name":"p.main","in":"b.go"}
{"unit":"u","rel":"uses","name":"p.f","in":"b.go"}'
H="{\"group\":\"g\",\"under\":[\"p\"]}
{\"unit\":\"ext\",\"rel\":\"publishes\",\"hole\":\"a topic is computed\",\"from-among\":\"g\"}"
run group-of-ext "$base
$G" "$H
$(R ext publishes)" ext
H=${H/\"unit\":\"ext\"/\"unit\":\"go\"}
H=$(echo "$H" | sed s/\"ext\"/\"go\"/)
run group-of-ext-named-go "$base
$G" "$H
$(R go publishes)" go
