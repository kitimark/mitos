module

public import Cli.Spelled
public import Cli.Proofs.Names
import all Cli.Names
import all Cli.Spelled

public section

/-!
# A question with a dot hides neither the operation nor the method
-/

namespace Cli
open Mitos

/-- For a pattern nothing changes, so what `Claims.lean` says of one still holds. -/
theorem Wired.look_star {w : Wired} {asked : String} (h : asked.contains '*' = true) : w.look asked = w.find asked := by
  simp [look, h]

/-- **What is found is exactly what is listed and fits**, as it is written or with a dot. So one answer is taken only if nothing else fits, and else
`mitos` asks which. A listed name that is the asked one letter by letter is taken first, as before (`exact_wins`). -/
theorem Wired.mem_look {w : Wired} {asked : String} (hs : asked.contains '*' = false) (h : ∀ x ∈ w.spots, x.2 ≠ (w.part asked).2) (s : State) :
    s ∈ w.look asked ↔ (s.point, s.name) ∈ w.spots ∧ (w.fits asked s = true ∨ w.fitsDotted asked s = true) := by
  have hn : (w.spots.any fun x => x.2 == (w.part asked).2 && w.fits asked ⟨x.1, x.2⟩) = false := by
    simp only [List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
    exact fun x hx he => absurd he (h x hx)
  simp only [look, hs, hn, Bool.or_self, Bool.false_eq_true, ite_false, List.mem_append, Wired.mem_find h, List.mem_filter, List.mem_map,
    Bool.and_eq_true, Bool.not_eq_true', Prod.exists]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨⟨p, n, hx, rfl⟩, h1, -⟩)
    · exact ⟨h2, .inl h1⟩
    · exact ⟨hx, .inr h1⟩
  · rintro ⟨hx, h1⟩
    by_cases h2 : w.fits asked s = true
    · exact .inl ⟨h2, hx⟩
    · exact .inr ⟨⟨s.point, s.name, hx, rfl⟩, h1.resolve_left h2, by simpa using h2⟩

/-- A name that is typed as it is listed means what it meant. -/
theorem Wired.exact_wins {w : Wired} {asked : String} {x : String × String} (hx : x ∈ w.spots) (h : x.2 = (w.part asked).2)
    (hf : w.fits asked ⟨x.1, x.2⟩ = true) : w.look asked = w.find asked := by
  have : (w.spots.any fun x => x.2 == (w.part asked).2 && w.fits asked ⟨x.1, x.2⟩) = true := List.any_eq_true.2 ⟨x, hx, by simp [h, h ▸ hf]⟩
  simp [look, this]

/-- info: 'Cli.Wired.mem_look' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wired.mem_look

end Cli
