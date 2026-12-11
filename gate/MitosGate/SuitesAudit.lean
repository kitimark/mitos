module

public import Lean.Meta.Basic
public import Lean.Compiler.CSimpAttr
public import Lean.Compiler.ExternAttr
public import Lean.Compiler.ImplementedByAttr
public import Lean.Compiler.InitAttr
public import Lean.Util.CollectAxioms
public import Lean.Util.Recognizers
public import MitosGate.AuditRun
public import MitosGate.AuditView
public import MitosGate.Base.Lookup
public import MitosGate.Base.Text
public import MitosGate.CtorIdx
public import MitosGate.DecideList
public import MitosGate.Imports
public import MitosGate.IndexMod
public import MitosGate.Parallel.Reorder
public import MitosGate.Parallel.Sched
public import MitosGate.ShardAggregate
public import MitosGate.SuitesRecord
public import MitosGate.SuitesVerify

public section

namespace MitosGate.SuitesAudit

open Lean

private def standardAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def auditedRoots : List Name :=
  [`MitosGate.Base.Lookup, `MitosGate.Base.Text, `MitosGate.DecideList, `MitosGate.IndexMod,
    `MitosGate.Parallel, `MitosGate.ShardAggregate, `MitosGate.SuitesRecord, `MitosGate.SuitesVerify,
    `MitosGate.Imports, `MitosGate.AuditView, `MitosGate.AuditRun]

private def fixtureRoots : List Name :=
  [`MitosGate.IndexMod.Fixture, `MitosGate.Parallel.Fixture, `MitosGate.ShardAggregate.Fixture,
    `MitosGate.SuitesRecord.Fixture, `MitosGate.SuitesVerify.Fixture, `MitosGate.AuditRun.Fixture]

private def otherCode (env : Environment) (n : Name) (c : ConstantInfo) : CoreM (List String) := do
  let total := (Compiler.isUnsafeRecName? n).map fun p =>
    (env.find? p).any (· matches .defnInfo { safety := .safe, .. })
  let made := c.isPartial && (← findDeclarationRanges? n).isNone
  let impl := Compiler.getImplementedBy? env n
  let byLean ← match n, impl with
    | .str p "_impl", none => CtorIdx.generatedCtorIdxImpl env p n
    | _, some t => CtorIdx.generatedCtorIdxImpl env n t
    | _, none => pure false
  let hasInit :=
    (getInitFnNameFor? env n).isSome || isIOUnitInitFn env n ||
      (getBuiltinInitFnNameFor? env n).isSome || isIOUnitBuiltinInitFn env n
  return (if c.isUnsafe && !byLean then ["unsafe"] else []) ++
    (if total == some false then ["the body of a partial definition"] else []) ++
    (if total == some true && !made then ["a compiled body written by hand"] else []) ++
    (if byLean then [] else impl.toList.map (s!"implemented_by {·}")) ++
    (if (getExternAttrData? env n).isSome then ["extern"] else []) ++
    (if hasInit then ["init"] else [])

private def statesSwap (e : Compiler.CSimp.Entry) (type : Expr) : Bool :=
  match type.eq? with
  | some (_, .const src us, .const dst vs) =>
    src == e.fromDeclName && dst == e.toDeclName && us == vs && us.all Level.isParam &&
      us.eraseDups.length == us.length
  | _ => false

private def csimpReasons (env : Environment) (n : Name) : CoreM (List String × Option Name) := do
  let csimps := (Compiler.CSimp.ext.getState env).map
  let some e := csimps.find? n | return ([], none)
  let mut r : List String := []
  match env.find? e.thmName with
  | none => r := r ++ [s!"csimp theorem {e.thmName} is missing"]
  | some info =>
    unless info matches .thmInfo _ do
      r := r ++ [s!"csimp {e.thmName} is not a theorem"]
    unless statesSwap e info.type do
      r := r ++ [s!"csimp {e.thmName} does not state @{e.fromDeclName} = @{e.toDeclName}"]
    for a in ← collectAxioms e.thmName do
      unless standardAxioms.contains a do
        r := r ++ [s!"csimp {e.thmName} uses axiom {a}"]
  match env.find? e.toDeclName with
  | none => r := r ++ [s!"csimp replacement {e.toDeclName} is missing"]
  | some replInfo =>
    for reason in ← otherCode env e.toDeclName replInfo do
      r := r ++ [s!"csimp replacement {e.toDeclName}: {reason}"]
  if (csimps.find? e.toDeclName).isSome then
    r := r ++ [s!"csimp replacement {e.toDeclName} is itself replaced by csimp"]
  return (r, some e.toDeclName)

def audit (_ : AuditView.PrivateView) : CoreM Unit := do
  let env ← getEnv
  let inAudited (n : Name) :=
    let u := privateToUserName n
    auditedRoots.any (·.isPrefixOf u)
  let everything := env.constants.fold
    (fun acc n c => if inAudited n then acc.push (n, c) else acc) #[]
  for r in auditedRoots do
    unless everything.any (fun (n, _) => r.isPrefixOf (privateToUserName n)) do
      throwError "SuitesAudit: no declaration found under {r}"
  let theorems := everything.filter fun (_, c) => c.isTheorem
  for fr in fixtureRoots do
    unless theorems.any (fun (n, _) => fr.isPrefixOf (privateToUserName n)) do
      throwError "SuitesAudit: no fixture theorem found under {fr}"
  for (n, _) in everything do
    for a in ← collectAxioms n do
      unless standardAxioms.contains a do
        throwError "SuitesAudit: {n} depends on non-standard axiom {a}"
  let trusted (n : Name) := (env.getModuleIdxFor? n).any fun i =>
    [`Init, `Std, `Lean].contains (env.header.moduleNames[i.toNat]!).getRoot
  let swaps := env.constants.fold (fun acc n c => match c.type.eq? with
    | some (_, .const _ _, .const g _) => if trusted n then acc else acc.push (n, g)
    | _ => acc) #[]
  for (n, _) in swaps do
    for a in ← collectAxioms n do
      unless standardAxioms.contains a do
        throwError "SuitesAudit: {n} can swap compiled code and depends on axiom {a}"
  let mut pending := everything.map (·.1) ++ swaps.map (·.2)
  for (src, e) in (Compiler.CSimp.ext.getState env).map.toList do
    unless trusted e.thmName do
      let (csReasons, csRepl) ← csimpReasons env src
      unless csReasons.isEmpty do
        throwError "SuitesAudit: {src} has invalid csimp override: {csReasons}"
      if let some repl := csRepl then
        pending := pending.push repl
  let mut seen : NameSet := {}
  let mut cursor := 0
  while cursor < pending.size do
    let n := pending[cursor]!
    cursor := cursor + 1
    if seen.contains n || trusted n then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    let reasons ← otherCode env n c
    unless reasons.isEmpty do
      throwError "SuitesAudit: {n} may run other code than its definition: {reasons}"
    let (csReasons, csRepl) ← csimpReasons env n
    unless csReasons.isEmpty do
      throwError "SuitesAudit: {n} has invalid csimp override: {csReasons}"
    if let some repl := csRepl then
      pending := pending.push repl
    let body := ((c.value? true).map (·.getUsedConstants)).getD #[]
    pending := pending ++ c.type.getUsedConstants ++ body |>.push (Compiler.mkUnsafeRecName n)

end MitosGate.SuitesAudit
