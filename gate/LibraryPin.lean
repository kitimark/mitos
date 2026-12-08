import MitosGate.LibraryLint
import MitosGate.Util

/-! Prints the library pin (`gate/library-pin.txt`). `mitos-gate libraries --write` and `--check`
run this file under `lake env lean --run`, from the repository root.

It must run in that process and not in `mitos-gate`: the pin's `attr`, `derive` and `option` lines
are what the tables of the process hold before any library is imported, and a gate that links a
library holds the library's entries there from the start. -/

open Lean MitosGate

-- This file's own imports are loaded before `main` runs, with their initializers. So they must
-- hold no library module.
#eval show Elab.Command.CommandElabM Unit from do
  for m in (← getEnv).header.moduleNames do
    unless [`Init, `Std, `Lean, `MitosGate].contains m.getRoot do
      throwError "gate/LibraryPin.lean imports {m}; it may load only the toolchain and library-free gate modules"

def main (args : List String) : IO UInt32 := do
  let root : System.FilePath := args.headD "."
  let toolchain := trim (← IO.FS.readFile (root / "lean-toolchain"))
  let manifest ← sha256 (← IO.FS.readFile (root / "core" / "lake-manifest.json"))
  IO.print (← LibraryLint.generatePin toolchain manifest)
  return 0
