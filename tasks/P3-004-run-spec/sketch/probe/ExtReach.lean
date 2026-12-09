import Mitos.Proofs.Run
import Lean
open Lean in
-- Walks the types and values of every declaration of `Mitos.Core.Spec.Run` (aux and private ones
-- included, as the lock's `aux=` digests do) and prints the module roots of the constants it reaches
-- outside that module. A `Mathlib` root would mean a new `ext` line in `statements.lock`.
#eval show CoreM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Mitos.Core.Spec.Run | throwError "no module"
  let inRun (n : Name) := env.getModuleIdxFor? n == some idx
  let mut pending : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if inRun n then pending := pending.push n
  let mut seen : NameSet := {}
  let mut outside : Std.HashMap Name NameSet := {}
  let mut i := 0
  while i < pending.size do
    let n := pending[i]!
    i := i + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    let used := c.type.getUsedConstants ++ ((c.value? true).map (·.getUsedConstants)).getD #[]
    for m in used do
      if inRun m then pending := pending.push m
      else
        let root := (env.getModuleIdxFor? m).map (fun j => (env.header.moduleNames[j.toNat]!).getRoot) |>.getD `here
        outside := outside.insert root ((outside.getD root {}).insert m)
  for (root, ns) in outside.toList do
    IO.println s!"{root}: {ns.toList.length} constants"
    if root == `Mathlib || root == `Batteries || root == `Cslib then
      IO.println s!"  {ns.toList}"
  IO.println s!"Mitos constants reached: {((outside.getD `Mitos {}).toList.map toString).toArray.qsort (· < ·)}"
