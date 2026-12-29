#!/usr/bin/env bash
# Install the pinned Lean in this container and build cli/. Usage: . handoff/setup.sh <empty tools folder>, from the root of the repository.
T=${1:?a folder for the tools}; v=$(sed 's/.*://' lean-toolchain); D="$T/lean-${v#v}-linux"
if [ ! -x "$D/bin/lake" ]; then
  mkdir -p "$T"
  # No zstd here, but Node 22 has it.
  curl -fsSL "https://releases.lean-lang.org/lean4/$v/lean-${v#v}-linux.tar.zst" -o "$T/lean.zst" &&
    node -e 'const z=require("zlib"),f=require("fs");require("stream").pipeline(f.createReadStream(process.argv[1]),z.createZstdDecompress(),process.stdout,e=>{if(e){console.error(e);process.exit(1)}})' "$T/lean.zst" | tar x -C "$T" && rm "$T/lean.zst"
fi
export PATH="$D/bin:$PATH"
lean --version && lake --dir cli build --wfail mitos-cli-test Mitos | tail -1
