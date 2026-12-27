import Lean

/-! Which declaration names which, read from the compiled environment and not from an index: a pair for
each constant in the type or the value of a declaration. A declaration that Lean generated counts as the
one that it comes from.

    lake --dir run env lean --run eval/code-index/LeanOracle.lean <module>... > pairs.tsv
-/

open Lean

/-- The declaration with a place in the source that `n` comes from. -/
partial def owner (env : Environment) (n : Name) : Name :=
  if n.isAnonymous then n
  else if (declRangeExt.find? (level := .server) env n).isSome && !n.isInternalDetail then n
  else owner env n.getPrefix

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mods := args.map String.toName
  let env ← importModules (mods.toArray.map fun m => { module := m, importAll := true }) {}
    (loadExts := true) (level := .private)
  let ours : Std.HashSet Name := .ofList mods
  let mine (n : Name) : Bool :=
    (env.getModuleIdxFor? n).any fun i => ours.contains env.header.moduleNames[i.toNat]!
  let out : Std.HashSet (Name × Name) := env.constants.fold (init := {}) fun out n c =>
    if !mine n then out else
      let o := owner env n
      c.getUsedConstantsAsSet.foldl (init := out) fun out u =>
        if mine u && !u.isInternalDetail && !o.isAnonymous && owner env u != o then
          out.insert (privateToUserName o, privateToUserName u) else out
  let proofs : NameSet := env.constants.fold (init := {}) fun s n c =>
    if mine n && c matches .thmInfo _ then s.insert (privateToUserName n) else s
  let h ← IO.getStdout
  for (o, u) in out do h.putStrLn s!"{o}\t{u}\t{if proofs.contains o then "proof" else "code"}"
