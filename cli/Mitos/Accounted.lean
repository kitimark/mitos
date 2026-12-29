module

public import Mitos.Ledger

@[expose] public section

/-!
# If each source tells the truth, no link is lost

Each true link is in the ledger or under a hole.
-/

namespace Mitos

/-- Each true link of these relations is in the ledger or under a hole. -/
def Accounted (L : Ledger) (rels : List String) (W : World) : Prop :=
  ∀ l, W l → l.rel ∈ rels → l ∈ L.links ∨ ∃ h ∈ L.holes rels, h.covers L.inGroup l = true

theorem Accounted.mono {L : Ledger} {rs rs' : List String} {W : World} (hr : ∀ r ∈ rs', r ∈ rs) (ha : Accounted L rs W) :
    Accounted L rs' W := by
  intro l hl h
  refine (ha l hl (hr _ h)).imp id fun ⟨o, ho, hc⟩ => ⟨o, ?_, hc⟩
  have hrel : o.rel = l.rel := by simp only [Hole.covers, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.1
  simp only [Ledger.holes, Ledger.silent, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at ho ⊢
  refine ho.imp id ?_
  rintro ⟨u, hu, r, ⟨-, hn⟩, rfl⟩
  exact ⟨u, hu, r, ⟨by simpa [← hrel] using h, hn⟩, rfl⟩

/-- `W u` is what is true in the unit `u`. -/
theorem Ledger.accounted (L : Ledger) (rels : List String) (W : String → World)
    (ht : ∀ p ∈ L.given rels, p.True L.inGroup (W p.unit)) :
    Accounted L rels fun l => ∃ u ∈ L.units, W u l := by
  rintro l ⟨u, hu, hl⟩ hr
  cases hf : L.parts.find? (fun p => p.unit == u && p.read.contains l.rel) with
  | some p =>
    have hp := List.mem_of_find?_eq_some hf
    have := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at this
    have hg : p ∈ L.given rels := List.mem_filter.2 ⟨hp, List.any_eq_true.2 ⟨_, this.2, List.contains_iff_mem.2 hr⟩⟩
    rcases ht p hg l (this.1 ▸ hl) this.2 with h | ⟨h, hh, hc⟩
    · exact .inl (List.mem_flatMap.2 ⟨p, hp, h⟩)
    · exact .inr ⟨h, List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, hh⟩), hc⟩
  | none =>
    refine .inr ⟨{ rel := l.rel, why := s!"nobody read `{l.rel}` in {u}" }, List.mem_append_right _ ?_,
      by simp [Hole.covers, Region.has]⟩
    refine List.mem_flatMap.2 ⟨u, hu, List.mem_map.2 ⟨l.rel, List.mem_filter.2 ⟨hr, ?_⟩, rfl⟩⟩
    rw [Bool.not_eq_true', List.any_eq_false]
    exact List.find?_eq_none.1 hf

/-! ### Links that a person wrote -/

/-- A link that somebody wrote by hand can name what is not there. Then the link that was meant is unknown at that
end, and is a hole. `known` is the names that the reader of that kind of thing listed. -/
def Link.slip (known : End → Name → Bool) (why : String) (l : Link) : Option Hole :=
  let side (e : End) : Region := if known e (l.near e) then .name (l.near e) else .any
  if known .src l.src && known .dst l.dst then none else some ⟨l.rel, side .src, side .dst, why⟩

/-- Whatever was meant is under the hole, as long as the ends that are known were right. -/
theorem Link.slip_covers {known : End → Name → Bool} {why : String} {l meant : Link} {h : Hole} {g : Groups}
    (hs : l.slip known why = some h) (hr : meant.rel = l.rel) (h1 : known .src l.src = true → meant.src = l.src)
    (h2 : known .dst l.dst = true → meant.dst = l.dst) : h.covers g meant = true := by
  unfold Link.slip at hs
  split at hs
  · cases hs
  · cases hs
    cases ha : known .src l.src <;> cases hb : known .dst l.dst <;> simp_all [Hole.covers, Region.has, Link.near]

/-- A link is let through only if both of its names are known. -/
theorem Link.slip_none {known : End → Name → Bool} {why : String} {l : Link} :
    l.slip known why = none ↔ known .src l.src = true ∧ known .dst l.dst = true := by
  simp [Link.slip]

end Mitos
