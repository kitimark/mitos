module

public import Std.Data.HashMap.Lemmas

@[expose] public section

/-!
`List.lookup` on an association list: a hit is a member, and with distinct keys the converse holds.
-/

namespace MitosGate.Base.Lookup

theorem mem_of_lookup_eq_some {α β : Type _} [BEq α] [LawfulBEq α] {xs : List (α × β)} {k : α}
    {v : β} (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  simp

theorem lookup_eq_some_iff_mem {α β : Type _} [BEq α] [LawfulBEq α] {xs : List (α × β)}
    (h : (xs.map (·.1)).Nodup) {k : α} {v : β} : xs.lookup k = some v ↔ (k, v) ∈ xs := by
  refine ⟨mem_of_lookup_eq_some, fun hm => ?_⟩
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hm
  refine List.lookup_eq_some_iff.2 ⟨l₁, l₂, rfl, fun p hp => ?_⟩
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at h
  simpa using fun e => h.2.2 _ (List.mem_map_of_mem hp) _ List.mem_cons_self e.symm

/-- Insert from the right so a duplicate key still selects its first value. -/
def firstIndex {α β : Type} [BEq α] [Hashable α] (xs : List (α × β)) : Std.HashMap α β :=
  (∅ : Std.HashMap α β).insertMany xs.reverse

theorem getElem?_firstIndex {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (xs : List (α × β)) (k : α) : (firstIndex xs)[k]? = xs.lookup k := by
  simp only [firstIndex, Std.HashMap.getElem?_insertMany_list,
    List.findSomeRev?_eq_findSome?_reverse, List.reverse_reverse]
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rcases p with ⟨a, b⟩
    by_cases h : a = k
    · simp [h]
    · simpa [List.lookup_cons, h, beq_eq_false_iff_ne.mpr (Ne.symm h)] using ih

end MitosGate.Base.Lookup
