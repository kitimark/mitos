module

public import Mitos.Sound

@[expose] public section

/-!
# An answer is complete exactly when nothing can be missing
-/

namespace Mitos
open Std

namespace Answer
variable {G : Graph} {q : Query} {starts : List State} (a : Answer G q starts) {W : World}

private theorem fresh (ls : List Link) : ∃ n, ∀ l ∈ ls, l.at_.length < n := by
  induction ls with
  | nil => exact ⟨0, by simp⟩
  | cons l ls ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max n (l.at_.length + 1), ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨by omega, fun x hx => by have := hn x hx; omega⟩

/-- Each side of each hole has a name. A hole without one hides nothing. -/
def Solid (L : Ledger) (rels : List String) : Prop := ∀ h ∈ L.holes rels, ∀ e, ∃ n, (h.side e).has L.inGroup n = true

/-- **A named hole matters.** For each one, the readers' words allow a link, not in the ledger, that the walk would
take from a state of the answer. -/
theorem hole_matters (hk : ∀ x, q.skip x = false) (hS : Solid G.ledger a.rels) {h : Hole} (hh : h ∈ a.holes) :
    ∃ s ∈ a.states, ∃ t l, l ∉ G.ledger.links ∧ Takes q s t l ∧
      Accounted G.ledger a.rels (fun x => x ∈ G.ledger.links ∨ x = l) := by
  simp only [holes, List.mem_filter, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨hh, w, hw, hr, s, hs, hp, hn⟩ := hh
  obtain ⟨m, hm⟩ := hS h hh w.given.other
  obtain ⟨n, hf⟩ := fresh G.ledger.links
  let l : Link := ⟨w.rel, if w.back then m else s.name, if w.back then s.name else m, String.ofList (List.replicate n 'x')⟩
  have hnear : l.near w.given = s.name := by cases hb : w.back <;> simp [l, Wire.given, Link.near, hb]
  have hcov : h.covers G.ledger.inGroup l = true := by
    cases hb : w.back <;> simp_all [l, Wire.given, End.other, Hole.side, Hole.covers]
  refine ⟨s, hs, ⟨w.target, l.far w.given⟩, l, fun hm => ?_, ⟨hk _, w, hw, hp, rfl, hnear, rfl⟩, ?_⟩
  · have := hf l hm; simp [l] at this
  · rintro x (hx | rfl) -
    · exact .inl hx
    · exact .inr ⟨h, hh, hcov⟩

/-- **Exact.** An answer is complete when, and only when, no code that fits the ledger has another link to take. -/
theorem complete_iff (hk : ∀ x, q.skip x = false) (hS : Solid G.ledger a.rels) :
    a.complete = true ↔
      ∀ W, Accounted G.ledger a.rels W → ∀ s ∈ a.states, ∀ t l, W l → Takes q s t l → l ∈ G.ledger.links := by
  refine ⟨fun hc W ha s hs t l hl ht => a.has_link hc ha hs hl ht, fun H => ?_⟩
  simp only [complete, List.isEmpty_iff]
  refine List.eq_nil_iff_forall_not_mem.2 fun h hh => ?_
  obtain ⟨s, hs, t, l, hn, ht, ha⟩ := a.hole_matters hk hS hh
  exact hn (H _ ha s hs t l (.inr rfl) ht)

end Answer

end Mitos
