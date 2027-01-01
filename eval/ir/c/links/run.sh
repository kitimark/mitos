#!/bin/bash
# run.sh <mitos-ir> <ir-c> <ir-go> <scratch>: what leads to what when two languages are in one program. CLANG, CC and LEAN are read.
here=$(cd "$(dirname "$0")" && pwd); ir=$1; c=$2; go=$3; out=${4:?}
ask() { printf '%-28s %-10s %-10s want %-4s %s\n' "$1" "$4" "$5" "$6" "$("$ir" reach "$2" "$3" "$4" "$5" 2>&1 | tr '\n' ' ' | cut -c1-120)"; }
mkdir -p "$out/go" "$out/lean"; cp "$here"/go/* "$out/go"; cp "$here"/lean/* "$out/lean"; cd "$out/go" || exit 1
go run . | tr '\n' ' '; echo
go tool cgo -importpath example.com/mix -objdir "$out/obj/" main.go
row() { printf '{"directory":"%s","file":"%s","command":"cc %s -c %s"}' "$1" "$2" "$3" "$2"; }
mkdir -p "$out/go-c"; echo "[$(row "$out/go" mix.c "-I$out/obj -I$out/go"),$(row "$out/obj" _cgo_export.c "-I$out/go"),$(row "$out/obj" main.cgo2.c "-I$out/go")]" > "$out/go-c/compile_commands.json"
both="$go,$c"; roots="$out/go,$out/go-c"
ask "Go alone" "$go" "$out/go" goToC target yes
ask "Go -> C" "$both" "$roots" goToC deep yes
ask "Go -> C -> Go" "$both" "$roots" goToC target yes
ask "Go -> C in the Go file" "$both" "$roots" goToCInGo deep yes
ask "C -> Go" "$both" "$roots" mix_up target yes
ask "C calls a pointer from Go" "$both" "$roots" goCallback back yes
ask "no link" "$both" "$roots" goQuiet target no
ask "no link" "$both" "$roots" goCallback target no
cp "$here/../../../../lean-toolchain" "$out/lean"; cd "$out/lean" || exit 1; inc=$(lean --print-prefix)/include
lean -c T.c T.lean; ${CLANG:-clang} -w "-I$inc" -c -o mix.o mix.c; leanc -o t T.c mix.o && ./t | tr '\n' ' '; echo
echo "[$(row "$out/lean" T.c "-I$inc"),$(row "$out/lean" mix.c "-I$inc")]" > compile_commands.json
ask "Lean -> C" "$c" "$out/lean" main deep yes
ask "Lean -> C -> Lean" "$c" "$out/lean" main l_inner yes
ask "C -> Lean" "$c" "$out/lean" mix_up l_inner yes
ask "no link" "$c" "$out/lean" lean_side deep no
