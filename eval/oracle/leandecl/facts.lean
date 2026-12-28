import Lean

/-! Prints each constant of the given modules whose type or value holds one of the watched constants.
Run by `TestLean` as `lean --run facts.lean <modules> <constants>`, two comma lists. -/

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot) (((← IO.getEnv "LEAN_PATH").getD "").splitOn ":" |>.map (⟨·⟩))
  let modules := (args[0]!.splitOn ",").map String.toName
  let watched := (args[1]!.splitOn ",").map String.toName
  unsafe withImportModules (modules.toArray.map ({ module := · })) {} (trustLevel := 1024) fun env => do
    for (m, d) in env.header.moduleNames.zip env.header.moduleData do
      if modules.contains m then
        for c in d.constants do
          for w in watched do
            if c.type.getUsedConstants.contains w then IO.println s!"{m}\t{c.name}\ttype\t{w}"
            if (c.value? (allowOpaque := true)).any (·.getUsedConstants.contains w) then
              IO.println s!"{m}\t{c.name}\tvalue\t{w}"
