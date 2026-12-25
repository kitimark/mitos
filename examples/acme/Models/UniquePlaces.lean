module

public import Mitos.Core

@[expose] public section

/-! A place in a file belongs to one entry, when the entries come in file order. -/

namespace Models

/-- In a list whose places rise, a place belongs to one entry. -/
theorem eq_of_place {α : Type} {l : List α} {f : α → Nat} (hl : l.Pairwise fun a b => f a < f b)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (h : f a = f b) : a = b := by
  induction hl with
  | nil => cases ha
  | cons h _ ih => grind

end Models
