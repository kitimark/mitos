import Lean.Meta.Basic
import MitosGate.Watch.Time
import MitosGate.Watch.Route
import MitosGate.Watch.Voice
import MitosGate.Watch.Observe
import MitosGate.Watch.KeyMap
import MitosGate.Watch.View
import MitosGate.Watch.View.Health
import MitosGate.Watch.Feed
import MitosGate.Watch.Shared
import MitosGate.Watch.Topic
import MitosGate.Watch.Wake

namespace MitosGate.WatchAudit

open Lean

def predicates : List Name :=
  [``MitosGate.Watch.SafeSegment, ``MitosGate.Watch.KeyMap.WF, ``MitosGate.Watch.KeyMap.Equiv,
    ``MitosGate.Watch.View.WF, ``MitosGate.Watch.View.Equiv, ``MitosGate.Watch.HeadRead.alone,
    ``MitosGate.Watch.Feed.WF, ``MitosGate.Watch.Feed.PollsBelow, ``MitosGate.Watch.Shared.Inv]

def propArity? (type : Expr) : Meta.MetaM (Option Nat) :=
  Meta.forallTelescopeReducing type fun xs body => do
    return if (← Meta.whnfD body) == .sort .zero then some xs.size else none

def auditedStatements : CoreM (Array Name) := do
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
  return found.qsort (·.toString < ·.toString)

end MitosGate.WatchAudit

#eval show Lean.CoreM Unit from discard MitosGate.WatchAudit.auditedStatements
