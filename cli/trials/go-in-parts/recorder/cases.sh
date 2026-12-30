S=${TRIAL:?}; H=$(cd "$(dirname "$0")" && pwd); A=$(ls -d $S/proto/tsreader/app-*/js/main.js); W=$S/tmp/c; rm -rf $W; mkdir -p $W; export NODE_NO_WARNINGS=1
mk(){ rm -rf $W/r $W/out; mkdir -p $W/r/src $W/out; cd $W/r; git init -q; cat > tsconfig.json <<X
{"extends":"./base.json","include":["src"]}
X
echo '{"compilerOptions":{"module":"esnext","moduleResolution":"bundler","preserveSymlinks":true,"paths":{"m/*":["./src/y/*"]}}}' > base.json; echo base.json > .gitignore; printf 'gen/\nsrc/ignored.ts\n' >> .gitignore
mkdir -p src/x src/y; echo 'export function f(){return 1}' | tee src/x/a.ts src/y/a.ts > /dev/null; echo 'import { f } from "m/a"; export function z(){ return f() }' > src/z.ts
echo 'import { f } from "./x/a"; export function l(){ return f() }' > ../out/l.ts; ln -s ../../out/l.ts src/l.ts; mkdir ../out/dd; echo 'export function q(){return 1}' > ../out/dd/q.ts; ln -s ../../out/dd src/dd
echo 'import * as t from "./thing"; export function u(){ return t.g() }' > src/u.ts; mkdir src/thing; echo 'export function g(){return 1}' > src/thing/index.ts; echo hi > README.md; git add -A; }
one(){ mk; eval "$3"; REC_OUT=$W/l node --import $H/rec.mjs $A $W/r > $W/o1; eval "$2"; r=$(node $H/check.mjs $W/l); e=$?; node $A $W/r > $W/o2; cmp -s $W/o1 $W/o2; o=$?; echo "$1 | output changed: $o | list says changed: $e | $(echo $r | sed 's/.*"first"://;s#[^ ]*/tmp/c/##g' | cut -c1-150)"; }
one "nothing" ":"
one "README edited" "echo x >> README.md"
one "1957-1 linked file outside" "sed -i 's/function l/function n/' ../out/l.ts"
one "1957-2 ignored tsconfig base" "sed -i 's#src/y#src/x#' base.json"
one "1957-3 file in a linked folder" "sed -i 's/function q/function p/' ../out/dd/q.ts"
one "new file in the linked folder" "echo 'export function new1(){}' > ../out/dd/new.ts"
one "new file shadows an import (thing.ts over thing/index.ts)" "echo 'export function g(){return 2}' > src/thing.ts"
one "new ignored file that include fits" "echo 'export function ig(){}' > src/ignored.ts"
one "new file in a new subfolder that include fits" "mkdir src/n; echo 'export function nn(){}' > src/n/n.ts"
one "deleted file" "rm src/x/a.ts"
one "new ignored package that an import could find" "mkdir -p node_modules/zz; echo node_modules >> .gitignore; echo '{\"name\":\"zz\",\"types\":\"i.d.ts\"}' > node_modules/zz/package.json; echo 'export function zz(): void' > node_modules/zz/i.d.ts" "echo 'import {zz} from \"zz\"; export function yy(){ zz() }' > src/yy.ts"
one "edit by content in node_modules d.ts" "echo 'export function other(): () => void; export function zz(): void' > node_modules/zz/i.d.ts" "mkdir -p node_modules/zz; echo node_modules >> .gitignore; echo '{\"name\":\"zz\",\"types\":\"i.d.ts\"}' > node_modules/zz/package.json; echo 'export function zz(): void' > node_modules/zz/i.d.ts;echo 'import {zz,other} from \"zz\"; export function yy(){ zz(); other()() }' > src/yy.ts"
one "file becomes a folder link" "rm src/y/a.ts; ln -s ../x/a.ts src/y/a.ts"
one "new tsconfig above (parent folder)" "echo '{}' > ../tsconfig.json"
one "touch only (time changes)" "touch src/z.ts"
