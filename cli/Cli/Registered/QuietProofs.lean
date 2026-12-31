module

public import Cli.Registered.Quiet

/-! # No use that `simp` leaves no trace of is lost -/

set_option autoImplicit false

public section

namespace Registered
open Lean

/-- **What `simp` used is found by one of the two**, if Lean elaborates a file from its top down, a file uses only what it imports, and Lean keeps
the file of each such use. These three are what we believe of Lean, and no theorem says them. -/
theorem quiet_covers {quiet : Nat → List Quiet} {files : List Nat} {can : Nat → Bool} {took : Option (Nat → Bool)} {file f : Nat}
    {q u : Quiet} {all : List Quiet} (hq : q ∈ quiet f) (hu : u ∈ all) (other : u.name ≠ q.name)
    (down : f = file → ∀ l c l' c', q.place = some (l, c) → u.place = some (l', c') → l < l' ∨ l = l' ∧ c < c')
    (imports : f ≠ file → f ∈ files ∧ can f = true) (keeps : f ≠ file → ∀ t, took = some t → t f = true) :
    q ∈ quietElsewhere quiet files can took ∨ q ∈ quiet file ∧ u ∈ q.users all := by
  by_cases h : f = file
  · subst h
    refine .inr ⟨hq, List.mem_filter.2 ⟨hu, ?_⟩⟩
    have : q.above u.place = true := by
      unfold Quiet.above
      split
      · next hp hu => simpa using down rfl _ _ _ _ hp hu
      · rfl
    simp [other, this]
  · refine .inl (List.mem_flatMap.2 ⟨f, List.mem_filter.2 ⟨(imports h).1, ?_⟩, hq⟩)
    cases took with
    | none => simp [(imports h).2]
    | some t => simp [(imports h).2, keeps h t rfl]

/-- And nothing that stands above it counts as a user. -/
theorem users_below {q u : Quiet} {all : List Quiet} (h : u ∈ q.users all) {l c l' c' : Nat} (hq : q.place = some (l, c))
    (hu : u.place = some (l', c')) : l < l' ∨ l = l' ∧ c < c' := by
  have h : ¬u.name = q.name ∧ q.above u.place = true := by simpa using (List.mem_filter.1 h).2
  simpa [Quiet.above, hq, hu] using h.2

end Registered
