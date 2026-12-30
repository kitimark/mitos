S=${TRIAL:?}; H=$(cd "$(dirname "$0")" && pwd); W=$S/tmp/gc
mk(){ rm -rf $W; mkdir -p $W/r/{x,z,rep/lib} $W/out/{d,ext}; cd $W/r; git init -q; printf 'module ex.com/r\ngo 1.24\nrequire ex.com/ext v0.0.0\nreplace ex.com/ext => ../out/ext\n' > go.mod; printf 'package x\nfunc F(){}\nfunc G(){}\n' > x/x.go; printf 'package z\nimport ("ex.com/r/d"; "ex.com/ext")\nfunc Z(){ d.D(); ext.E() }\n' > z/z.go; printf 'package d\nimport "ex.com/r/x"\nfunc D(){ x.F() }\n' > ../out/d/d.go; ln -s ../out/d d; printf 'module ex.com/ext\ngo 1.24\n' > ../out/ext/go.mod; printf 'package ext\nfunc E(){}\n' > ../out/ext/e.go; printf '//go:build special\npackage x\nfunc T(){ G() }\n' > x/tag.go; echo hi > README.md; mkdir docs; printf 'gen.go\n' > .gitignore; git add -A; }
one(){ mk; unset GOFLAGS; eval "$3"; python3 $H/gokey.py rec $W/r $W/l; eval "$2"; r=$(python3 $H/gokey.py chk $W/l); e=$?; $S/proto/reader-base $W/r > $W/o2 2>&1; cmp -s $W/l.out $W/o2; o=$?; echo "$1 | output changed: $o | list says changed: $e | $r"; unset GOFLAGS; }
one "nothing" ":"
one "README edited" "echo x >> README.md"
one "1957-3 linked folder edited" "sed -i 's/x.F/x.G/' ../out/d/d.go"
one "new file in the linked folder" "printf 'package d\nfunc New(){}\n' > ../out/d/n.go"
one "new file, ignored by Git" "printf 'package x\nfunc Gen(){}\n' > x/gen.go"
one "new package in a new folder" "mkdir -p docs/p; printf 'package p\nfunc P(){}\n' > docs/p/p.go"
one "deleted file" "rm x/tag.go; printf 'package x\n' > x/q.go; rm x/q.go x/x.go; printf 'package x\nfunc F(){ G() }\nfunc G(){}\n' > x/x2.go"
one "replaced module outside edited" "printf 'package ext\nfunc E(){}\nfunc e2(){}\n' > ../out/ext/e.go"
one "GOFLAGS=-tags=special" "export GOFLAGS=-tags=special"
one "go.work appears in the parent" "printf 'go 1.24\nuse ./r\nuse ./out/ext\n' > ../go.work"
one "test file edited (not read)" "printf 'package x\nfunc h(){ }\n' > x/x_test.go" "printf 'package x\n' > x/x_test.go"
one "go.sum appears" "echo > go.sum"
one "file moved to another place of Git: testdata go.mod" "mkdir -p docs/testdata; printf 'module t\n' > docs/testdata/go.mod"
one "new nested go.mod takes a package away" "printf 'module ex.com/zz\ngo 1.24\n' > x/go.mod; sed -i 's/x.F()//;s/import.*//' ../out/d/d.go; git checkout -q -- . 2>/dev/null"
