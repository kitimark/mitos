module

public import Mitos.Core.Spec.Rules

@[expose] public section

namespace Mitos.Impl.Rules

/-- The pair leads from `x`, or from a node already seen, to one that is not. -/
def fires {α : Type} [DecidableEq α] (x : α) (seen : List α) (e : α × α) : Bool :=
  (e.1 == x || seen.contains e.1) && !seen.contains e.2

def impactGo {α : Type} [DecidableEq α] (x : α) (rest : List (α × α)) (seen : List α) : List α :=
  match h : rest.find? (fires x seen) with
  | none => seen
  | some e =>
    have : (rest.erase e).length < rest.length := by
      have hm := List.mem_of_find?_eq_some h
      have := List.length_pos_of_mem hm
      rw [List.length_erase_of_mem hm]
      omega
    impactGo x (rest.erase e) (e.2 :: seen)
termination_by rest.length

def impact : Mitos.Rules.Impact := fun _ _ es x => impactGo x es []

end Mitos.Impl.Rules
