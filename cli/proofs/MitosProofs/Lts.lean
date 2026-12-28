module

public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Mitos.Wiring

@[expose] public section

/-!
# A question as a labelled transition system of CSLib

The states of a walk are its states, and the links are its labels. What CSLib proves about such systems then holds for
answers.
-/

set_option autoImplicit false

namespace Mitos
open Cslib

/-- A question in a world. -/
def lts (T : Steps) (W : World) : LTS State Link where
  Tr s l t := IsHop T W ⟨s, l, t⟩

variable {T : Steps} {V W : World} {a b : State}

theorem Reach.canReach (h : Reach T W a b) : (lts T W).CanReach a b := by
  induction h with
  | here => exact LTS.CanReach.refl _ _
  | @hop h _ hh ih => obtain ⟨ls, hl⟩ := ih; exact ⟨ls ++ [h.link], hl.stepR _ hh⟩

theorem _root_.Cslib.LTS.CanReach.reach (h : (lts T W).CanReach a b) : Reach T W a b := by
  obtain ⟨ls, h⟩ := h
  refine LTS.mtrInv_of_trInv (lts := lts T W) (p := Reach T W a) (fun s l t ht hs => .hop hs ht) _ _ _ h .here

/-- What an answer means is what CSLib calls reachable. -/
theorem reach_iff_canReach : Reach T W a b ↔ (lts T W).CanReach a b := ⟨Reach.canReach, LTS.CanReach.reach⟩

/-! ### A walk back -/

/-- A walk over wires stays on spots. -/
private theorem Reach.spot {ws : List Wire} {W : World} (hW : Plain W) {s : State} {p a : String}
    (h : Reach (onward ws) W (spot p a) s) : ∃ q b, s = Mitos.spot q b := by
  induction h with
  | here => exact ⟨p, a, rfl⟩
  | @hop h _ hh _ =>
    obtain ⟨hl, st, hst, -, -, he⟩ := hh
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hst
    obtain ⟨x, y, hx, hy⟩ := hW _ hl
    cases hb : w.back
    · exact ⟨w.target, y, by simp [he, Wire.step, Step.next, Term.eval, Link.far, hb, hy, Mitos.spot]⟩
    · exact ⟨w.target, x, by simp [he, Wire.step, Step.next, Term.eval, Link.far, hb, hx, Mitos.spot]⟩

private theorem reach_back {ws : List Wire} {W : World} (hW : Plain W) {p a : String} {s : State}
    (h : Reach (onward ws) W (spot p a) s) : Reach (backward ws) W s (spot p a) := by
  induction h with
  | here => exact .here
  | @hop h hr hh ih =>
    obtain ⟨q, b, hq⟩ := hr.spot hW
    obtain ⟨r, c, hc⟩ := (Reach.hop hr hh).spot hW
    obtain ⟨before, link, after⟩ := h
    subst hq hc
    obtain ⟨_, first⟩ := (Reach.hop (h := ⟨spot r c, link, spot q b⟩) .here ((Wire.hop_flip hW).2 hh)).canReach
    obtain ⟨_, rest⟩ := ih.canReach
    exact LTS.CanReach.reach ⟨_, first.comp _ rest⟩

/-- "What does this reach?" and "what reaches this?" are one question. -/
theorem back_iff {ws : List Wire} {W : World} (hW : Plain W) {p a q b : String} :
    Reach (backward ws) W (spot q b) (spot p a) ↔ Reach (onward ws) W (spot p a) (spot q b) := by
  constructor
  · intro h
    have hb : backward ws = onward (ws.map Wire.flip) := by simp [backward, onward]
    have := reach_back (ws := ws.map Wire.flip) hW (hb ▸ h)
    have hf : backward (ws.map Wire.flip) = onward ws := by
      simp [backward, onward, Wire.flip, Function.comp_def]
    exact hf ▸ this
  · exact reach_back hW

/-! ### A better reader -/

section
variable {L L' : Ledger} {start : State} {n n' : Nat} {x y : Answer}

/-- **A complete answer is the whole behaviour.** In each world that fits what the readers said, a walk from the start
can do exactly what the ledger shows, step by step. -/
theorem complete_bisim (h : ask L T start n = some x) (hc : x.complete = true) (hW : Agrees L W) :
    LTS.IsBisimulation (lts T (· ∈ L.links)) (lts T W) fun s t => s = t ∧ Reach T (· ∈ L.links) start s := by
  have acc : ∀ y ∈ x.leansOn L T, Accounted L W y := fun y hy => by
    obtain ⟨u, hu, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hy
    exact hW.2.2 u hu r
  rintro s _ ⟨rfl, hs⟩ l
  refine ⟨fun t ht => ⟨t, IsHop.mono ht (hW.1 _ ht.1), rfl, .hop hs ht⟩, fun t ht => ?_⟩
  have hx := (ask_complete h hc hW.2.1 acc).2 ⟨s, l, t⟩ (hs.mono hW.1) ht
  have hl := ((ask_sound h (W := fun _ => True) fun _ _ => trivial).2 _ hx).2
  have ht' : IsHop T (· ∈ L.links) ⟨s, l, t⟩ := IsHop.mono ht hl
  exact ⟨t, ht', rfl, .hop hs ht'⟩

/-- So every way through the code is a way through the ledger, link by link. -/
theorem complete_traces (h : ask L T start n = some x) (hc : x.complete = true) (hW : Agrees L W) :
    (lts T (· ∈ L.links)).traces start = (lts T W).traces start :=
  (complete_bisim h hc hW).traceEq ⟨rfl, .here⟩

/-- `L'` comes from a better reader of the same code: it has every link of `L`, any link more was under a hole of `L`,
it has no hole that `L` did not have, and no name more in a group that limits a hole. -/
structure Better (L L' : Ledger) : Prop where
  units : L'.units = L.units
  links : ∀ l ∈ L.links, l ∈ L'.links
  agrees : Agrees L (· ∈ L'.links)
  holes : ∀ u r p, L.report? u r = some p → ∃ p', L'.report? u r = some p' ∧ ∀ h ∈ p'.holes, h ∈ p.holes
  groups : ∀ g n, L'.groups g n = true → L.groups g n = true

theorem Better.touches (hb : Better L L') {o : Hole} {q : Ask} (h : o.touches L'.groups q = true) :
    o.touches L.groups q = true := by
  unfold Hole.touches at h ⊢
  cases hq : q.given <;> simp only [hq, Hole.allows, Bool.and_eq_true] at h ⊢
  · exact h
  · refine ⟨h.1, ?_⟩
    cases hg : o.among with
    | none => rfl
    | some g => exact hb.groups g _ (by simpa [hg] using h.2)

/-- **A better reader never changes a complete answer.** It is complete again, with the same steps. -/
theorem complete_stable (hb : Better L L') (h : ask L T start n = some x) (hc : x.complete = true)
    (h' : ask L' T start n' = some y) (hw : y.whole = true) :
    y.complete = true ∧ ∀ s, s ∈ y.hops ↔ s ∈ x.hops := by
  have back : ∀ s ∈ y.hops, s ∈ x.hops := fun s hs => by
    have snd := ask_sound h' (W := (· ∈ L'.links)) fun z hz => ((ask_sound h' (W := fun _ => True) fun _ _ => trivial).2 z hz).2
    have acc : ∀ y ∈ x.leansOn L T, Accounted L (· ∈ L'.links) y := fun y hy => by
      obtain ⟨u, hu, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hy
      exact hb.agrees.2.2 u hu r
    have hg := grounded_sound (W := (· ∈ L'.links)) (start := start) (ask_parts h').2.1
      (fun z hz => (snd.2 z hz).2) (by simpa using .here) s hs
    exact (ask_complete h hc hb.agrees.2.1 acc).2 s hg.1 (snd.2 s hs).1
  have states : ∀ s ∈ y.states, s ∈ x.states := by
    rw [Answer.states, Answer.states, (ask_parts h).1, (ask_parts h').1]
    simp only [statesOf, List.mem_cons, List.mem_map]
    rintro s (rfl | ⟨z, hz, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨z, back z hz, rfl⟩
  have hd : y.complete = true := by
    simp only [Answer.complete, Bool.and_eq_true, List.isEmpty_iff] at hc ⊢
    refine ⟨hw, List.eq_nil_iff_forall_not_mem.2 fun d hd => ?_⟩
    rw [(ask_parts h').2.2.2, List.mem_eraseDups] at hd
    obtain ⟨q, hq, hd⟩ := List.mem_flatMap.1 hd
    obtain ⟨s, hs, st, hst, hp, rfl⟩ := mem_asksOf.1 (List.mem_eraseDups.1 hq)
    have none_ : L.doubts (st.ask s) = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 fun e he => ?_
      have : e ∈ x.doubts := by
        rw [(ask_parts h).2.2.2, List.mem_eraseDups]
        exact List.mem_flatMap.2 ⟨_, List.mem_eraseDups.2 (mem_asksOf.2 ⟨s, states s hs, st, hst, hp, rfl⟩), he⟩
      simp [hc.2] at this
    simp only [Ledger.doubts, List.mem_flatMap, hb.units] at hd
    obtain ⟨u, hu, hd⟩ := hd
    have hn := List.flatMap_eq_nil_iff.1 none_ u hu
    split at hn
    · cases hn
    · next p hr =>
      obtain ⟨p', hr', hh⟩ := hb.holes u _ p hr
      simp only [hr', List.mem_map, List.mem_filter] at hd
      obtain ⟨o, ⟨ho, ht⟩, -⟩ := hd
      simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff] at hn
      exact hn o (hh o ho) (hb.touches ht)
  refine ⟨hd, fun s => ⟨back s, fun hs => ?_⟩⟩
  have snd := ask_sound h (W := (· ∈ L'.links)) fun z hz =>
    hb.links _ ((ask_sound h (W := fun _ => True) fun _ _ => trivial).2 z hz).2
  have hg := grounded_sound (W := (· ∈ L'.links)) (start := start) (ask_parts h).2.1
    (fun z hz => hb.links _ (snd.2 z hz).2) (by simpa using .here) s hs
  refine (ask_complete h' hd (fun l hl => hb.units ▸ hb.agrees.2.1 l hl) fun _ _ _ _ l hl _ _ => .inl hl).2 s hg.1 (snd.2 s hs).1

end

/-! Lean's own three axioms and no other. -/

/-- info: 'Mitos.back_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms back_iff
/-- info: 'Mitos.complete_traces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms complete_traces
/-- info: 'Mitos.complete_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms complete_stable

end Mitos
