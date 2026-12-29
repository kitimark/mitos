module

import all Cli.Wired
public import Cli.Wired

/-!
Prototype for the slice `ask`: what `Wired.unlisted` promises. `mitos ask 'a*' --to b` and a rule with a `*` say NO or `[holds]` for
names that nobody listed too, and `leads_no` takes that as an assumption (`hn`, `hf`). This is the proof of the real `Wired.unlisted`,
without a change to it.
-/

namespace Cli
open Mitos Std

theorem mem_byRel (ws : List Wire) (x : Wire) :
    x ∈ (ws.foldl (init := (∅ : HashMap String (List Wire))) fun m x => m.insert x.rel (x :: m.getD x.rel [])).getD x.rel [] ↔ x ∈ ws := by
  suffices ∀ m : HashMap String (List Wire), x ∈ (ws.foldl (fun m x => m.insert x.rel (x :: m.getD x.rel [])) m).getD x.rel [] ↔
      x ∈ m.getD x.rel [] ∨ x ∈ ws by simpa using this ∅
  induction ws with
  | nil => simp
  | cons w ws ih =>
    intro m
    rw [List.foldl_cons, ih, HashMap.getD_insert]
    split
    · next h => rw [eq_of_beq h]; simp only [List.mem_cons]; grind
    · next h => simp only [List.mem_cons]; grind

/-- **If no hole can have a name that nobody listed, then each true link starts at a listed name.** So a `*` stands for all that is
listed, and for nothing else that leads anywhere. -/
theorem Wired.unlisted_nil {w : Wired} {q : Query} {W : World} (h : w.unlisted q = [])
    (hs : ∀ l ∈ w.graph.ledger.links, ∀ x ∈ q.wires, x.rel = l.rel → (x.source, l.near x.given) ∈ w.spots)
    (ha : Accounted w.graph.ledger q.rels W) :
    ∀ l, W l → ∀ x ∈ q.wires, x.rel = l.rel → (x.source, l.near x.given) ∈ w.spots := by
  intro l hl x hx hr
  have hrel : l.rel ∈ q.rels := by simp only [Query.rels, List.mem_eraseDups, List.mem_map]; exact ⟨x, hx, hr⟩
  rcases ha l hl hrel with hm | ⟨o, ho, hc⟩
  · exact hs l hm x hx hr
  · simp only [Hole.covers, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨h0, h1⟩, h2⟩ := hc
    simp only [Wired.unlisted, List.filter_eq_nil_iff, List.any_eq_true, not_exists, not_and] at h
    have := h o ho x (by rw [h0, ← hr]; exact (mem_byRel q.wires x).2 hx)
    cases hb : x.back <;> simp only [Wire.given, hb, Link.near] at this ⊢
    · cases hz : o.src <;> simp_all [Region.has]
    · cases hz : o.dst <;> simp_all [Region.has]

#print axioms Wired.unlisted_nil
end Cli
