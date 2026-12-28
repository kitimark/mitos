module

import PR.Commands
import Bench.Compare
meta import PR.Commands
meta import Bench.Compare

/- The adapter authenticates the event and API, projects only human owner
comments and resolves the head at the comment time. Bind the event's
main and the requested head throughout measurement and publication.
The live PR still determines eligibility, never the measured revisions. -/
namespace Dispatch

open Lean (FromJson Json fromJson?)

structure Comment where
  id : Nat
  body : String
  edited : Bool
  deriving FromJson

structure Snapshot where
  request : Nat
  body : String
  run : Nat
  deliveries : List Nat
  comments : List Comment
  base : String
  head : String
  expectedBase : String
  expectedHead : String
  target : String
  state : String
  draft : Bool
  baseRepo : Nat
  headRepo : Nat
  deriving FromJson

def current (s : Snapshot) : Bool :=
  let history := PR.benchHistory (s.comments.map fun c => ⟨c.id, c.body, c.edited⟩)
  PR.benchWord s.body == some .sample &&
    history.contains (s.request, .sample) && history.all (·.1 ≤ s.request)

theorem current_sample {s : Snapshot} (h : current s) :
    PR.benchWord s.body = some .sample ∧ PR.landWord s.body = none := by
  simp only [current, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, PR.disjoint h.1.1⟩

def allow (s : Snapshot) : Bool :=
  current s && s.state == "open" && !s.draft && s.target == "main" &&
    s.baseRepo == 1448527965 && s.headRepo == 1448527965 &&
    Bench.Compare.revision s.base && Bench.Compare.revision s.head &&
    s.base == s.expectedBase && s.head == s.expectedHead &&
    s.deliveries.contains s.run && s.deliveries.all (s.run ≤ ·)

theorem bound {s : Snapshot} (h : allow s) :
    PR.benchWord s.body = some .sample ∧ s.baseRepo = s.headRepo ∧
    s.base = s.expectedBase ∧ s.head = s.expectedHead ∧
    s.run ∈ s.deliveries ∧ ∀ r ∈ s.deliveries, s.run ≤ r := by
  simp [allow] at h
  have visible : current s := by grind
  have sample := (current_sample visible).1
  grind

def decideRequest (text : String) : Except String Bool := do
  return allow (← fromJson? (← Json.parse text))

end Dispatch

public def main : IO UInt32 := do
  let line ← (← IO.getStdin).getLine
  return if let .ok true := Dispatch.decideRequest line then 0 else 1
