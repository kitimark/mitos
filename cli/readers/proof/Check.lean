import Lean
import Extension

/-!
# Whether an extension runs what it proved

`mitos` runs this next to an extension that says `(proved)`. Each line that it prints is a reason to refuse it. The
proof is about the definitions that Lean's kernel knows. An attribute can put other code in their place, and then the
proof says nothing about what runs.
-/

set_option autoImplicit false

open Lean

/-- Code of Lean itself and of `Mitos` is trusted. A module below this folder is the author's, whatever its name. `mitos` compares
the text of the other modules of `Mitos` with its own: see `texts`. -/
def trusted (here sysroot : String) (m : Name) : IO Bool := do
  let file := (← IO.FS.realPath (← findOLean m)).toString
  return file.startsWith s!"{sysroot}/" || (m.getRoot == `Mitos && !file.startsWith here)

def reasons : CoreM (Array String) := do
  let env ← getEnv
  let here := (← IO.FS.realPath (← IO.currentDir)).toString
  let sysroot := (← IO.FS.realPath (← findSysroot)).toString
  let mut foreign : Std.HashSet Nat := {}
  for (m, i) in env.header.moduleNames.zipIdx do
    unless ← trusted here sysroot m do foreign := foreign.insert i
  let theirs (n : Name) := (env.getModuleIdxFor? n).any fun i => foreign.contains i.toNat
  let mut out := #[]
  -- Without this, `main` could print what it likes.
  let isMain := match env.find? `main with
    | some c => c.value? (allowOpaque := true) == some (mkApp (mkConst ``Mitos.Proved.main) (mkConst `extension))
    | none => false
  unless isMain do out := out.push "`main` is not `extension.main`"
  let mut axioms := (← collectAxioms `extension).toList
  -- A theorem can also tell the compiler to run something else. The proof of the extension does not mention it.
  for (n, _) in env.constants.fold (fun l n c => if theirs n then (n, c) :: l else l) [] do
    if Compiler.hasCSimpAttribute env n then axioms := axioms ++ (← collectAxioms n).toList
  for a in axioms.eraseDups do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do out := out.push s!"its proof rests on {a}"
  -- What runs, from `main` on. A theorem does not run.
  let mut seen : NameSet := {}
  let mut todo := [`main, `extension]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    unless seen.contains n || !theirs n do
      seen := seen.insert n
      let some c := env.find? n | continue
      if c matches .thmInfo _ then continue
      if let some by_ := Compiler.getImplementedBy? env n then
        -- `partial` does this too. The proof cannot say anything about such a function, so nothing is claimed.
        unless by_ == n ++ `_unsafe_rec do out := out.push s!"{n} runs {by_} in its place (implemented_by)"
      if isExtern env n then out := out.push s!"{n} runs code that is not Lean (extern)"
      if (getExportNameFor? env n).isSome then out := out.push s!"{n} can take the place of other code (export)"
      if c.isUnsafe then out := out.push s!"{n} is unsafe"
      if let some v := c.value? (allowOpaque := true) then todo := v.getUsedConstants.toList ++ todo
  return out

/-- Each module of `Mitos` with the hash of the text that Lake built it from. -/
def texts : CoreM (List (Name × String)) := do
  (← getEnv).header.moduleNames.toList.filter (·.getRoot == `Mitos) |>.mapM fun m => do
    let trace ← try IO.FS.readFile ((← findOLean m).withExtension "trace") catch _ => pure ""
    let inputs := ((Json.parse trace).bind (·.getObjValAs? (Array Json) "inputs")).toOption.getD #[]
    return (m, (inputs.findSome? fun
      | .arr #[.str p, .str h] => if p.endsWith ".lean" then some h else none
      | _ => none).getD "unknown")

#eval show CoreM Unit from do for (m, h) in ← texts do IO.println s!"mitos: {m} {h}"
#eval show CoreM Unit from do for r in ← reasons do IO.println s!"no: {r}"
#eval IO.println "checked"
