module

public import Std.Data.HashMap

public section

/-! # Tables that are quick to ask: the members of a list by a key, each list in its order -/

namespace Ir
open Std

variable {α κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] [LawfulHashable κ]

@[expose] def group (key : α → κ) (xs : List α) : HashMap κ (List α) :=
  xs.foldr (fun x m => m.insert (key x) (x :: m.getD (key x) [])) ∅

theorem mem_group (key : α → κ) (xs : List α) (k : κ) (a : α) : a ∈ (group key xs).getD k [] ↔ a ∈ xs ∧ key a = k := by
  induction xs with
  | nil => simp [group]
  | cons x xs ih =>
    simp only [group, List.foldr_cons] at ih ⊢
    rw [HashMap.getD_insert]
    by_cases h : key x = k
    · subst h; simp [ih]; constructor
      · rintro (h | h)
        · subst h; exact ⟨.inl rfl, rfl⟩
        · exact ⟨.inr h.1, h.2⟩
      · rintro ⟨h | h, e⟩
        · exact .inl h
        · exact .inr ⟨h, e⟩
    · simp [h, ih]
      rintro e rfl
      exact absurd e h
theorem some_group (key : α → κ) (xs : List α) (k : κ) : (!((group key xs).getD k []).isEmpty) = true ↔ ∃ x ∈ xs, key x = k := by
  have := mem_group key xs k
  cases h : (group key xs).getD k [] with
  | nil => simp only [h] at this; simpa using fun x hx e => by simpa [hx, e] using this x
  | cons a r => simp only [h] at this; simpa using ⟨a, (this a).1 (by simp)⟩

end Ir
