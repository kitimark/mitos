#!/bin/bash
# B6: a second script with the same name takes a check out of a COMPLETE answer.  tests-twonames.sh <mitos> <lean-toolchain>
set -eu; m=$(realpath "$1"); t=$(realpath "$2"); d=$(mktemp -d); trap 'rm -rf "$d"' EXIT; cd "$d"; git init -q; mkdir x y; cp "$t" lean-toolchain
printf 'name = "toy"\n[[lean_lib]]\nname = "Toy"\n' > lakefile.toml; echo 'def a := 1' > Toy.lean; echo 'echo hi' > x/go.sh; echo 'echo hi' > y/other.sh
printf '#!/bin/bash\ncd "$1"\nbash go.sh\n' > all.sh; chmod +x all.sh
printf '[[check]]\nrun = "./all.sh x"\nwhen = "always"\n' > mitos.toml
save() { git add -A; git -c user.name=t -c user.email=t@example.invalid commit -qm s; }
save; echo "== one go.sh";  "$m" checks x/go.sh
git mv y/other.sh y/go.sh; save; echo "== two";  "$m" checks x/go.sh; echo "== and it is run:"; ./all.sh x
