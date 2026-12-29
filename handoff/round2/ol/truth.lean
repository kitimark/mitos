import Lean
open Lean

/-! Dump every constant of the given modules: kind, module, own declaration range, constants in type and value. -/

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

/-- `Expr.proj` names its structure and field without a constant. -/
def projs (env : Environment) (e : Expr) : IO (Array Name) := do
  let r ← IO.mkRef #[]
  e.forEach fun
    | .proj s k _ => r.modify (·.push (s ++ ((getStructureFields env s)[k]?.getD (.mkSimple s!"#{k}"))))
    | _ => pure ()
  r.get

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot) [args.head!]
  enableInitializersExecution
  let mods := args.tail!.map String.toName
  let env ← importModules (mods.toArray.map fun m => { module := m, importAll := true }) {} (loadExts := true) (level := .private)
  let mine (m : Name) := [`Mitos, `Cli, `Main, `CliTest].contains m.getRoot
  let names := env.header.moduleNames
  let mut n := 0
  for (m, d) in names.zip env.header.moduleData do
   unless mine m do continue
   for (c, i) in d.constNames.zip d.constants do
    let r? : Option DeclarationRanges := declRangeExt.find? (level := .server) env c <|> declRangeExt.find? (level := .exported) env c
    let range := r?.map fun r => (r.range.pos.line, r.range.endPos.line, r.selectionRange.pos.line)
    let vs ← match i.value? (allowOpaque := true) with
      | some v => pure ((v.getUsedConstants ++ (← projs env v)).map toString)
      | none => pure #[]
    let js := Json.mkObj [
      ("name", toString c), ("user", toString (privateToUserName c)), ("private", toJson (isPrivateName c)), ("kind", kind i), ("module", toString m),
      ("range", match range with | some (a, b, s) => toJson [a, b, s] | none => Json.null),
      ("inst", toJson (Meta.isInstanceCore env c)), ("internal", toJson c.isInternalDetail),
      ("proj", toJson (env.isProjectionFn c)), ("struct", toJson (isStructure env c)),
      ("fields", toJson (if isStructure env c then (getStructureFields env c).toList.map toString else [])),
      ("implBy", match Lean.Compiler.getImplementedBy? env c with | some x => toJson (toString x) | none => Json.null),
      ("type", toJson (i.type.getUsedConstants.map toString)),
      ("value", toJson vs)]
    IO.println js.compress
    n := n + 1
  IO.eprintln s!"{n} constants"
