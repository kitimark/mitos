M=/home/user/mitos/.claude/worktrees/agent-a72b5e6b47db9edf2/cli/.lake/build/bin/mitos
rm -rf more; mkdir more; cd more; git init -q
printf 'module x\ngo 1.24\n' > go.mod;
printf 'package main\n\nfunc main() {}\nfunc other() {}\n' > main.go
L='rel = "uses"
from = "x.main"
to = "x.other"
'
for h in '[[link]]' '[link]'; do echo "== $h"; printf 'use = ["grpc"]\n%s\n%s' "$h" "$L" > mitos.toml; $M ask main; echo "exit $?"; done
echo "== TypeScript without a tsconfig.json"
echo 'use = ["grpc"]' > mitos.toml
mkdir web; printf 'import { other } from "./other";\nexport function page() { return other(); }\n' > web/page.ts; printf 'export function other() { return 1; }\n' > web/other.ts
$M ask other --back; echo "exit $?"; $M ask web/other.other --back; echo "exit $?"
$M doctor
