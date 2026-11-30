#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
ws=$tmp/workspace
mkdir "$ws"
cp -R examples/acme/{Models,Plugins,models.lock,lean-toolchain} "$ws/"

cat > "$tmp/Inputs.lean" <<'LEAN'
import MitosGate.Accept

open MitosGate.Accept

def main (args : List String) : IO Unit := do
  let [ws] := args | throw <| IO.userError "expected workspace"
  let workspace := System.FilePath.mk ws
  let c := { workspace, plugin := "ToyRequire", model := "Models.ToyRequire.model" : Config }
  let .ok inputs ← (provenance c (workspace / "Plugins/ToyRequire.lean")).run
    | throw <| IO.userError "the example workspace failed provenance"
  let files := inputs.models.files.toList
  let data := inputs.models.data.toList
  let casePath := "Models/ToyRequire/Corpus/cases/deps"
  let bytes ← IO.FS.readFile (workspace / casePath)
  IO.FS.writeFile (workspace / casePath) "new data"
  unless files.all (isModule ·.1) && data.all (fun f => !isModule f.1) &&
      (files.lookup "Models/ToyRequire.lean").isSome && data.lookup casePath == some bytes do
    throw <| IO.userError "model modules and captured corpus bytes differ from the workspace"
LEAN
lake env lean --run "$tmp/Inputs.lean" "$ws"
cp examples/acme/Models/ToyRequire/Corpus/cases/deps "$ws/Models/ToyRequire/Corpus/cases/deps"

refused() {
  local path=$1 message=$2 cause=${3:-} result=0
  timeout 60 lake exe mitos-gate accept --workspace "$ws" --plugin ToyRequire \
    --model Models.ToyRequire.model >"$tmp/out" 2>&1 || result=$?
  if [[ $result != 1 ]] || ! grep -Fq -- "$message" "$tmp/out" ||
     ! grep -Fxq "VERDICT: REJECTED (gate 0: provenance$cause)" "$tmp/out"; then
    cat "$tmp/out" >&2
    echo "expected gate 0 to refuse $path" >&2
    exit 1
  fi
  echo "ok $path"
}

corpus=Models/ToyRequire/Corpus
extra=Models/ToyRequire/metadata.txt
printf 'fixture\n' > "$ws/$extra"
refused "$extra" "$extra is not in models.lock"
lake exe mitos-gate lock-models --workspace "$ws"
rm "$ws/$extra"
refused "$extra" "models.lock lists $extra, which is not a file under Models/"
cp examples/acme/models.lock "$ws/models.lock"

mkfifo "$ws/$corpus/cases/pipe"
refused 'FIFO' "$corpus/cases/pipe is neither a regular file nor a directory" ': I/O error'
rm "$ws/$corpus/cases/pipe"

printf '\xff' > "$ws/$corpus/cases/octet"
refused 'non-UTF-8' "$corpus/cases/octet" ': I/O error'
rm "$ws/$corpus/cases/octet"

ln -s deps "$ws/$corpus/cases/link"
refused "$corpus/cases/link" "$corpus/cases/link is neither a regular file nor a directory" ': I/O error'
rm "$ws/$corpus/cases/link"

mv "$ws/$corpus" "$ws/data"
ln -s ../../data "$ws/$corpus"
refused "$corpus" "$corpus is neither a regular file nor a directory" ': I/O error'
rm "$ws/$corpus"
mv "$ws/data" "$ws/$corpus"

mv "$ws/Models" "$ws/modules"
ln -s modules "$ws/Models"
refused Models 'Models is not a directory' ': I/O error'
rm "$ws/Models"
ln -s absent "$ws/Models"
refused 'dangling Models' 'Models is not a directory' ': I/O error'

rm "$ws/Models"
lake exe mitos-gate lock-models --workspace "$ws"
[[ -f $ws/models.lock && ! -s $ws/models.lock ]]
echo 'ok absent Models'
