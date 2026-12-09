module

public import Lean.Meta.Basic
public import Lean.Compiler.ExternAttr
public import Lean.Compiler.ImplementedByAttr
public import Lean.Compiler.InitAttr
public import Lean.Util.Recognizers
public import MitosGate.AuditView
public import MitosGate.CtorIdx
public import MitosGate.Watch.Time
public import MitosGate.Watch.Route
public import MitosGate.Watch.Voice
public import MitosGate.Watch.Observe
public import MitosGate.Watch.KeyMap
public import MitosGate.Watch.View
public import MitosGate.Watch.View.Health
public import MitosGate.Watch.Feed
public import MitosGate.Watch.Shared
public import MitosGate.Watch.Topic
public import MitosGate.Watch.Wake
public import MitosGate.Watch.Deliver.Report
public import MitosGate.Watch.Deliver.Move
public import MitosGate.Watch.Render

@[expose] public section

namespace MitosGate.WatchAudit

open Lean

def predicates : List Name :=
  [``MitosGate.Watch.SafeSegment, ``MitosGate.Watch.KeyMap.WF, ``MitosGate.Watch.KeyMap.Equiv,
    ``MitosGate.Watch.View.WF, ``MitosGate.Watch.View.Equiv, ``MitosGate.Watch.HeadRead.alone,
    ``MitosGate.Watch.Feed.WF, ``MitosGate.Watch.Feed.PollsBelow, ``MitosGate.Watch.Shared.Inv,
    ``MitosGate.Watch.newClose, ``MitosGate.Watch.Shared.noNewsSince]

def propArity? (type : Expr) : Meta.MetaM (Option Nat) :=
  Meta.forallTelescopeReducing type fun xs body => do
    return if (← Meta.whnfD body) == .sort .zero then some xs.size else none

def otherCode (env : Environment) (n : Name) (c : ConstantInfo) : CoreM (List String) := do
  let total := (Compiler.isUnsafeRecName? n).map fun p =>
    (env.find? p).any (· matches .defnInfo { safety := .safe, .. })
  let made := c.isPartial && (← findDeclarationRanges? n).isNone
  let impl := Compiler.getImplementedBy? env n
  let byLean ← match n, impl with
    | .str p "_impl", none => CtorIdx.generatedCtorIdxImpl env p n
    | _, some t => CtorIdx.generatedCtorIdxImpl env n t
    | _, none => pure false
  return (if c.isUnsafe && !byLean then ["unsafe"] else []) ++
    (if total == some false then ["the body of a partial definition"] else []) ++
    (if total == some true && !made then ["a compiled body written by hand"] else []) ++
    (if byLean then [] else impl.toList.map (s!"implemented_by {·}")) ++
    (if (getExternAttrData? env n).isSome then ["extern"] else []) ++
    (if (getInitFnNameFor? env n).isSome || isIOUnitInitFn env n then ["init"] else [])

def auditedStatements (_ : AuditView.PrivateView) : CoreM (Array Name) := do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let inWatch (n : Name) := (`MitosGate.Watch).isPrefixOf (privateToUserName n)
  let everything := (← getEnv).constants.fold
    (fun acc n c => if inWatch n then acc.push (n, c) else acc) #[]
  let theorems := everything.filter fun (_, c) => c.isTheorem
  unless theorems.any (fun (n, _) => (`MitosGate.Watch.Fixture).isPrefixOf (privateToUserName n)) do
    throwError "no fixture theorem found"
  let mut found : Array Name := #[]
  for (n, c) in everything do
    unless c matches .defnInfo _ | .inductInfo _ | .opaqueInfo _ do continue
    let some arity ← (propArity? c.type).run' | continue
    if arity == 0 then
      unless theorems.any (fun (_, t) => t.type.isConstOf n) do
        throwError "the statement {n} has no theorem"
      found := found.push n
    else unless predicates.contains n do
      throwError "{n} is a definition into Prop that takes arguments: write a statement outside \
        any `variable` section, or name a predicate in `MitosGate.WatchAudit.predicates`"
  if found.isEmpty then throwError "no statement found"
  for p in predicates do
    unless everything.any (·.1 == p) do throwError "the predicate {p} is not defined"
  for (n, _) in everything do
    for a in ← collectAxioms n do
      unless standard.contains a do
        throwError "{n} depends on the axiom {a}"
  let env ← getEnv
  let trusted (n : Name) := (env.getModuleIdxFor? n).any fun i =>
    [`Init, `Std, `Lean].contains (env.header.moduleNames[i.toNat]!).getRoot
  let swaps := env.constants.fold (fun acc n c => match c.type.eq? with
    | some (_, .const _ _, .const g _) => if trusted n then acc else acc.push (n, g)
    | _ => acc) #[]
  for (n, _) in swaps do
    for a in ← collectAxioms n do
      unless standard.contains a do
        throwError "{n} can swap compiled code and depends on the axiom {a}"
  let mut pending := everything.map (·.1) ++ swaps.map (·.2)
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
      throwError "{n} may run other code than its definition: {reasons}"
    let body := ((c.value? true).map (·.getUsedConstants)).getD #[]
    pending := pending ++ c.type.getUsedConstants ++ body |>.push (Compiler.mkUnsafeRecName n)
  return found.qsort (·.toString < ·.toString)

end MitosGate.WatchAudit
