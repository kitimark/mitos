module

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
  induction xs with
  | nil => simp
  | cons e xs ih =>
    obtain ⟨a, b⟩ := e
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    simp only [List.lookup_cons, List.mem_cons]
    by_cases hk : k = a
    · subst hk
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and]
      refine ⟨fun e => Or.inl e.symm, ?_⟩
      rintro (e | hm)
      · exact e.symm
      · exact absurd ⟨(k, v), hm, rfl⟩ h.1
    · have : (k == a) = false := by simpa using hk
      simp [this, hk, ih h.2]

end MitosGate.Base.Lookup
