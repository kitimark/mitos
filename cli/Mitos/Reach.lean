module

public import Mitos.Walk

@[expose] public section

/-!
# Facts about walks: they join, and backward is the same question
-/

namespace Mitos

theorem Reach.here {q W starts s} (h : s ∈ starts) : Reach q W starts s := ⟨0, .here h⟩

theorem Reach.hop {q W starts s t l} (h : Reach q W starts s) (hl : W l) (ht : Takes q s t l) :
    Reach q W starts t := h.elim fun n h => ⟨n + 1, .hop h hl ht⟩

/-- A new fact never removes an answer. -/
theorem ReachIn.mono {q V W starts n t} (h : ∀ l, V l → W l) (r : ReachIn q V starts n t) :
    ReachIn q W starts n t := by
  induction r with
  | here hs => exact .here hs
  | hop _ hl ht ih => exact .hop ih (h _ hl) ht

/-! ### Backward is the same question -/

theorem Reach.trans {q W s t u} (h1 : Reach q W [s] t) (h2 : Reach q W [t] u) : Reach q W [s] u := by
  obtain ⟨n, h2⟩ := h2
  induction h2 with
  | here hs => simp at hs; subst hs; exact h1
  | hop _ hl ht ih => exact ih.hop hl ht

theorem Takes.flip {q s t l} (hq : ∀ x, q.skip x = false) (h : Takes q s t l) : Takes q.flip t s l := by
  obtain ⟨-, w, hw, hs, hr, hn, ht⟩ := h
  refine ⟨hq _, w.flip, List.mem_map.2 ⟨w, hw, rfl⟩, by simp [Wire.flip, ht], hr, ?_, ?_⟩
  · cases hb : w.back <;> simp_all [Wire.flip, Wire.given, Link.near, Link.far, End.other]
  · cases s; cases hb : w.back <;> simp_all [Wire.flip, Wire.given, Link.near, Link.far, End.other]

/-- What leads to `b` is what the flipped question reaches from `b`. -/
theorem Reach.back {q W a b} (hq : ∀ x, q.skip x = false) (h : Reach q W [a] b) : Reach q.flip W [b] a := by
  obtain ⟨n, h⟩ := h
  induction h with
  | here hs => simp at hs; subst hs; exact .here List.mem_cons_self
  | hop _ hl ht ih => exact ((Reach.here List.mem_cons_self).hop hl (ht.flip hq)).trans ih

theorem Query.flip_flip (q : Query) : q.flip.flip = q := by
  have : ∀ w : Wire, w.flip.flip = w := fun w => by cases w; simp [Wire.flip]
  cases q; simp [Query.flip, List.map_map, Function.comp_def, this]

theorem Query.flip_rels (q : Query) : q.flip.rels = q.rels := by
  simp [Query.flip, Query.rels, List.map_map, Function.comp_def, Wire.flip]

theorem Reach.of_mem {q W A a t} (ha : a ∈ A) (h : Reach q W [a] t) : Reach q W A t := by
  obtain ⟨n, h⟩ := h
  induction h with
  | here hs => simp at hs; subst hs; exact .here ha
  | hop _ hl ht ih => exact ih.hop hl ht

theorem Reach.from_one {q W A t} (h : Reach q W A t) : ∃ a ∈ A, Reach q W [a] t := by
  obtain ⟨n, h⟩ := h
  induction h with
  | here hs => exact ⟨_, hs, .here List.mem_cons_self⟩
  | hop _ hl ht ih => obtain ⟨a, ha, h⟩ := ih; exact ⟨a, ha, h.hop hl ht⟩

/-- Many starts and many goals: some start leads to some goal exactly when it does so backward. -/
theorem Reach.back_iff {q W A B} (hq : ∀ x, q.skip x = false) :
    (∃ b ∈ B, Reach q W A b) ↔ ∃ a ∈ A, Reach q.flip W B a := by
  constructor
  · rintro ⟨b, hb, h⟩; obtain ⟨a, ha, h⟩ := h.from_one; exact ⟨a, ha, .of_mem hb (h.back hq)⟩
  · rintro ⟨a, ha, h⟩; obtain ⟨b, hb, h⟩ := h.from_one
    have := h.back (q := q.flip) hq
    rw [q.flip_flip] at this; exact ⟨b, hb, .of_mem ha this⟩

end Mitos
