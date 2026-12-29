import Lean
open Lean
/-- Each constant of `Mitos.*` modules: its name without the module of a private name, its type, and for a definition its value. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (args.toArray.map fun a => { module := a.toName, importAll := true }) {} (loadExts := false)
  let mut out := #[]
  for (n, c) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if (`Mitos).isPrefixOf env.header.moduleNames[i.toNat]! then
        let strip (n : Name) := (privateToUserName n)
        let ex (e : Expr) := e.replace fun | .const n us => some (.const (strip n) us) | _ => none
        let v := match c with | .defnInfo d => hash (ex d.value) | _ => 0
        if n.isInternal && !isPrivateName n then continue
        out := out.push s!"{strip n} {hash (ex c.type)} {v}"
  for l in out.qsort (· < ·) do IO.println l
