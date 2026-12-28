import Lean

/-!
Which declarations use a name directly, from the terms that Lean compiled and without `mitos`. From the root of a built tree:

    lake env lean --run research_notes/redesign/trial/Truth.lean <name>,<name> <folder of compiled files>... -- <module>...

A helper that Lean makes, such as `f.match_1` or `f._proof_1`, belongs to the declaration that it is named after. That several
declarations share a `match` is not a use of the first one.
-/

set_option autoImplicit false

open Lean

/-- The last part of a helper: `eq_1`, `eq_def`, `match_1` or `_proof_1`. A lemma can be named `eq_of_le`. -/
def helper (s : String) : Bool :=
  s.startsWith "_" || s == "eq_def" ||
    ["eq_", "match_"].any fun k => s.startsWith k && (s.drop k.length).all fun c => c.isDigit || c == '_'

partial def ownerIn (env : Environment) : Name → Name
  | n@(.str p s) =>
    if !helper s && (declRangeExt.find? (level := .server) env n).isSome then n
    else if p.isAnonymous then n else ownerIn env p
  | n@(.num p _) => if p.isAnonymous then n else ownerIn env p
  | .anonymous => .anonymous

/-- Lean gives a helper of a public declaration a private name. -/
def owner (env : Environment) (n : Name) : Name :=
  let o := ownerIn env n
  let o := if o == `_private then ownerIn env ((privateToUserName? n).getD n) else o
  match o with
  | .str p "repr" => if (toString p).splitOn ".inst" |>.length |> (· > 1) then p else o
  | _ => o

def shared : Name → Bool
  | .str _ s => ["match_", "_sparseCasesOn_", "_proof_"].any (s.startsWith ·)
  | _ => false

unsafe def main (args : List String) : IO Unit := do
  let folders := (args.drop 1).takeWhile (· != "--")
  let modules := (args.dropWhile (· != "--")).drop 1
  initSearchPath (← findSysroot) (folders.map (System.FilePath.mk ·))
  let env ← importModules (modules.toArray.map fun m => { module := m.toName, importAll := true }) {} (level := .private)
  let asked := ((args.headD "").splitOn ",").map (·.toName)
  let own := Std.HashSet.ofList (modules.map (·.toName))
  let mut users : Std.HashMap Name (Std.HashSet String) := {}
  for (n, c) in env.constants.fold (init := (#[] : Array (Name × ConstantInfo))) fun a n c => a.push (n, c) do
    unless (env.getModuleIdxFor? n).any fun i => own.contains env.header.moduleNames[i]! do continue
    let value := ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    let user := owner env n
    for d in c.type.getUsedConstants ++ value do
      let used := owner env d
      if asked.contains used && used != user && !shared d then
        users := users.insert used ((users.getD used {}).insert (toString ((privateToUserName? user).getD user)))
  for a in asked do
    for u in (users.getD a {}).toArray.qsort (· < ·) do IO.println s!"{a}\t{u}"
