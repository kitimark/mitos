M=/home/user/mitos/.claude/worktrees/agent-a72b5e6b47db9edf2/cli/.lake/build/bin/mitos
S=$PWD/race; rm -rf $S; mkdir -p $S/bin $S/p; cd $S
printf '#!/bin/sh\n[ "$1" = build ] || exit 0\nprintf "#!/bin/sh\\nsleep 1.5\\ncat $1/lines.txt\\n" > reader; chmod +x reader\n' > bin/go
cat > bin/go <<'E'
#!/bin/sh
[ "$1" = build ] || exit 0
printf '#!/bin/sh\nsleep 2\ncat "$1/lines.txt"\n' > reader; chmod +x reader
E
chmod +x bin/go; cd p; git init -q; echo module x > go.mod; echo 'use = ["grpc"]' > mitos.toml
R(){ for r in uses can-be sends serves; do echo "{\"unit\":\"u\",\"rel\":\"$r\",\"read\":true}"; done; }
(echo '{"unit":"u","rel":"uses","from":"p.main","to":"p.f","at":"a.go:1"}'; R) > lines.txt; cp lines.txt ../v1
git add -A; git -c user.name=t -c user.email=t@e commit -qm t
a(){ PATH=$S/bin:$PATH XDG_CACHE_HOME=$S/c $M ask p.main 2>&1; }
(sleep 1; (echo '{"unit":"u","rel":"uses","name":"p.main"}'; R) > lines.txt) & a; wait
cp ../v1 lines.txt; git status --short; echo "-- the file is as committed again"; a
rm -rf .git/mitos-read;  echo "-- cache removed"; a
