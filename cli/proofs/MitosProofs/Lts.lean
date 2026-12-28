module

public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Mitos.Views

@[expose] public section

/-!
# A question as a labelled transition system of CSLib

The states of a walk are its states, and the links are its labels. What CSLib proves about such systems then holds for
answers.
-/

namespace Mitos
open Cslib

/-- A question in a world. -/
def lts (q : Query) (W : World) : LTS State Link where
  Tr s l t := W l ∧ Takes q s t l

variable {q : Query} {V W : World} {a b : State}

theorem Reach.canReach (h : Reach q W [a] b) : (lts q W).CanReach a b := by
  obtain ⟨n, h⟩ := h
  induction h with
  | here hs => simp at hs; subst hs; exact LTS.CanReach.refl _ _
  | @hop _ _ _ l _ hl ht ih => obtain ⟨ls, h⟩ := ih; exact ⟨ls ++ [l], h.stepR _ ⟨hl, ht⟩⟩

theorem _root_.Cslib.LTS.CanReach.reach (h : (lts q W).CanReach a b) : Reach q W [a] b := by
  obtain ⟨ls, h⟩ := h
  exact LTS.mtrInv_of_trInv (lts := lts q W) (p := Reach q W [a]) (fun s l t ht hs => hs.hop ht.1 ht.2) _ _ _ h
    (.here List.mem_cons_self)

/-- What an answer means is what CSLib calls reachable. -/
theorem reach_iff_canReach : Reach q W [a] b ↔ (lts q W).CanReach a b := ⟨Reach.canReach, LTS.CanReach.reach⟩

/-! ### A complete answer -/

section
variable {G G' : Graph} {starts : List State} {x : Answer G q starts} {y : Answer G' q starts}

/-- **A complete answer is the whole behaviour.** In each world that fits what the readers said, a walk from a start
can do exactly what the ledger shows, step by step. -/
theorem complete_bisim (hc : x.complete = true) (hs : ∀ l ∈ G.ledger.links, W l) (ha : Accounted G.ledger x.rels W) :
    LTS.IsBisimulation (lts q (· ∈ G.ledger.links)) (lts q W) fun s t => s = t ∧ Reach q (· ∈ G.ledger.links) starts s := by
  rintro s _ ⟨rfl, r⟩ l
  refine ⟨fun t ht => ⟨t, ⟨hs _ ht.1, ht.2⟩, rfl, r.hop ht.1 ht.2⟩, fun t ht => ?_⟩
  obtain ⟨n, rn⟩ := r
  obtain ⟨k, hk, -⟩ := x.least rn
  have hl := x.has_link hc ha (x.mem_states.2 ⟨k, hk⟩) ht.1 ht.2
  exact ⟨t, ⟨hl, ht.2⟩, rfl, Reach.hop ⟨n, rn⟩ hl ht.2⟩

/-- So every way through the code is a way through the ledger, link by link. -/
theorem complete_traces (hc : x.complete = true) (hs : ∀ l ∈ G.ledger.links, W l) (ha : Accounted G.ledger x.rels W)
    (h : a ∈ starts) : (lts q (· ∈ G.ledger.links)).traces a = (lts q W).traces a :=
  (complete_bisim hc hs ha).traceEq ⟨rfl, .here h⟩

/-! ### A better reader -/

/-- `L'` comes from better readers of the same code: it has every link of `L`, and each link more was under a hole of
`L`. It has no hole that `L` did not have, and no name more in a group that limits a hole. -/
structure Better (L L' : Ledger) (rels : List String) : Prop where
  links : ∀ l ∈ L.links, l ∈ L'.links
  agrees : Accounted L rels (· ∈ L'.links)
  holes : ∀ h ∈ L'.holes rels, h ∈ L.holes rels
  groups : ∀ g n, L'.inGroup g n = true → L.inGroup g n = true

/-- **A better reader never changes a complete answer.** It is complete again, with the same states. -/
theorem complete_stable (hb : Better G.ledger G'.ledger x.rels) (hc : x.complete = true) :
    y.complete = true ∧ ∀ s, s ∈ y.states ↔ s ∈ x.states := by
  have back : ∀ s ∈ y.states, s ∈ x.states := fun s hs => by
    obtain ⟨k, hk⟩ := y.mem_states.1 hs
    obtain ⟨k', hk', -⟩ := x.all hc hb.agrees (y.sound (fun _ _ _ _ h hp => y.parent_mem h hp) hk)
    exact x.mem_states.2 ⟨k', hk'⟩
  have forth : ∀ s ∈ x.states, s ∈ y.states := fun s hs => by
    obtain ⟨k, hk⟩ := x.mem_states.1 hs
    obtain ⟨k', hk', -⟩ := y.least (x.sound (W := (· ∈ G'.ledger.links)) (fun _ _ _ _ h hp => hb.links _ (x.parent_mem h hp)) hk)
    exact y.mem_states.2 ⟨k', hk'⟩
  have same : ∀ s, s ∈ y.states ↔ s ∈ x.states := fun s => ⟨back s, forth s⟩
  have hr : y.rels = x.rels := by
    simp only [Answer.rels]
    congr 2
    refine List.filter_congr fun w _ => ?_
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact exists_congr fun s => and_congr_left' (same s)
  refine ⟨?_, same⟩
  simp only [Answer.complete, List.isEmpty_iff, Answer.holes, List.filter_eq_nil_iff, hr] at hc ⊢
  intro h hh hbad
  refine hc h (hb.holes h hh) ?_
  simp only [List.any_eq_true, Bool.and_eq_true] at hbad ⊢
  obtain ⟨w, hw, hrel, s, hs, hp, hn⟩ := hbad
  refine ⟨w, hw, hrel, s, back s hs, hp, ?_⟩
  cases he : h.side w.given with
  | any => rfl
  | name m => simpa [he, Region.has] using hn
  | group g => simp only [he, Region.has] at hn ⊢; exact hb.groups g _ hn

end

/-! Lean's own three axioms and no other. -/

/-- info: 'Mitos.reach_iff_canReach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_iff_canReach
/-- info: 'Mitos.complete_traces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms complete_traces
/-- info: 'Mitos.complete_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms complete_stable

end Mitos
