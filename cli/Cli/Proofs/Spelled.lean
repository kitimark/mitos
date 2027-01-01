module

public import Cli.Spelled
public import Cli.Proofs.Names
public import Cli.Proofs.Unique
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

theorem Wired.look_listed {w : Wired} {asked : String} {s : State} (h : s ∈ w.look asked) : (s.point, s.name) ∈ w.spots := by
  have find {s : State} (h : s ∈ w.find asked) : (s.point, s.name) ∈ w.spots := by
    simp only [find, List.mem_map] at h
    obtain ⟨x, hx, rfl⟩ := h
    split at hx
    · exact (List.mem_filter.1 hx).1
    · exact (List.mem_filter.1 (List.mem_filter.1 hx).1).1
  simp only [look] at h
  split at h
  · exact find h
  · rcases List.mem_append.1 h with h | h
    · exact find h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_filter.1 h).1; exact hx

/-- **No kind of thing is passed over.** What is listed and fits is in `hidden`, or something of its kind was found. -/
theorem Wired.look_or_hidden {w : Wired} {asked : String} {s : State} (hs : asked.contains '*' = false) (hx : (s.point, s.name) ∈ w.spots) (hf : w.fits asked s = true) :
    s ∈ w.hidden asked ∨ ∃ t ∈ w.look asked, t.point = s.point := by
  by_cases h : (w.look asked).any (·.point == s.point) = true
  · obtain ⟨t, ht, he⟩ := List.any_eq_true.1 h
    exact .inr ⟨t, ht, by simpa using he⟩
  · refine .inl ?_
    simp only [hidden, hs, Bool.false_eq_true, ite_false, List.mem_filter, List.mem_map, Prod.exists]
    exact ⟨⟨s.point, s.name, hx, rfl⟩, by simp [hf, h]⟩

theorem mem_firstOf {α : Type} {ls : List (List α)} {x : α} (h : x ∈ firstOf ls) : ∃ l ∈ ls, x ∈ l := by
  unfold firstOf at h
  cases hf : ls.find? (!·.isEmpty) with
  | none => rw [hf] at h; cases h
  | some l => exact ⟨l, List.mem_of_find?_eq_some hf, by simpa [hf] using h⟩

theorem Wired.requests_listed {w : Wired} {asked : String} {s : State} (h : s ∈ (w.requests asked).1) : (s.point, s.name) ∈ w.spots := by
  have all {f : String × String → Bool} {p : State → Bool} (h : s ∈ ((w.spots.filter f).map fun x => (⟨x.1, x.2⟩ : State)).filter p) : (s.point, s.name) ∈ w.spots := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_filter.1 h).1; exact (List.mem_filter.1 hx).1
  unfold requests at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · exact all h
    split at h
    · exact all h
    split at h
    · exact all h
    · exact all (List.mem_filter.1 h).1

/-- **Another form of a name leads only to what is listed.** `mitos` asks for one only if `look` finds nothing. -/
theorem Wired.others_listed {w : Wired} {homes : Homes} {mods : List (String × String)} {asked : String} {s : State} (h : s ∈ w.others homes mods asked) :
    (s.point, s.name) ∈ w.spots := by
  simp only [others] at h
  split at h
  · exact w.requests_listed h
  split at h
  · cases h
  · obtain ⟨l, hl, hs⟩ := mem_firstOf h
    have look {n : Option String} (h : s ∈ (n.map w.look).getD []) : (s.point, s.name) ∈ w.spots := by
      cases n with
      | none => cases h
      | some n => exact w.look_listed h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 (mem_unique.1 hs)
      obtain ⟨f, -, hf⟩ := List.mem_flatMap.1 hx
      obtain ⟨l, hl, hs⟩ := mem_firstOf hf
      have here {p : State → Bool} {q : State → Bool} (h : s ∈ ((w.spots.map fun (p, n) => (⟨p, n⟩ : State)).filter p).filter q) : (s.point, s.name) ∈ w.spots := by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_filter.1 (List.mem_filter.1 h).1).1; exact hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact here (List.mem_filter.1 hs).1
      · exact here hs
    all_goals exact look hs

/-- info: 'Cli.Wired.others_listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wired.others_listed
/-- info: 'Cli.Wired.mem_look' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wired.mem_look

end Cli
