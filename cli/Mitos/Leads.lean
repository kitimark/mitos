module

public import Mitos.Find
public import Mitos.Ways

@[expose] public section

/-!
# Whether one thing leads to another
-/

namespace Mitos
open Std

/-- How `A` leads to `B`. -/
inductive Leads where
  | way (goal : State) (links : List (State × Link))
  /-- It does not, if these sources tell the truth. -/
  | no (sources : List Part)
  /-- Nobody knows, because both ends have holes. -/
  | unknown (near far : List Hole)

/-- The nearest of `B`, or `t`. -/
def Answer.first {G q starts} (a : Answer G q starts) (B : List State) (t : State) : State :=
  ((a.nearest.map (·.1)).find? fun s => decide (s ∈ B) && decide (s ∈ a.states)).getD t

/-- One end that was read whole is enough for a "no", so the far end is asked if the near one does not settle it. A name
with a `*` also stands for names that nobody listed, and a walk cannot start there. So `near` says whether `A` has every
start, and `far` whether `B` has every goal. `none` is a bug of the search. -/
def leads (G : Graph) (q : Query) (A B : List State) (near far : Bool := true) : Option Leads := do
  let a ← ask G q A
  match B.find? (· ∈ a.states) with
  | some t => return .way (a.first B t) (a.way (a.first B t))
  | none =>
    if near && a.complete then return .no a.given
    let b ← ask G q.flip B
    return if far && b.complete then .no b.given else .unknown a.holes b.holes

variable {G : Graph} {q : Query} {A B : List State} {near far : Bool}

/-- **A "no" is one in the code**, for each start `F` and each goal `T` that was meant, listed or not. It is enough that the
listed ones of one end are all of them, and that the links that are known lead to no other one at the other end. The question can
leave states out (`skip`), and then the "no" is about the ways without them. No start is one of these, and no listed goal. -/
theorem leads_no {W : World} {g : List Part} {F T : State → Prop} (hA : ∀ s ∈ A, q.skip s = false)
    (hB : ∀ t ∈ B, q.skip t = false) (hs : ∀ s, F s → q.skip s = false)
    (h : leads G q A B near far = some (.no g)) (ha : Accounted G.ledger q.rels W)
    (hn : near = true → (∀ s, F s → s ∈ A) ∧ ∀ t, T t → Reach q (· ∈ G.ledger.links) A t → t ∈ B)
    (hf : far = true → (∀ t, T t → t ∈ B) ∧ ∀ s, F s → Reach q.flip (· ∈ G.ledger.links) B s → s ∈ A) :
    ∀ s t, F s → T t → ¬ Reach q W [s] t := by
  have hk := hs
  intro s t hs ht hr
  simp only [leads, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, haa, h⟩ := h
  split at h
  · simp at h
  · next hno =>
    have out : ∀ b ∈ B, b ∉ a.states := fun b hb => by simpa using List.find?_eq_none.1 hno b hb
    split at h
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hF, hT⟩ := hn hc.1
      refine a.not_reached hc.2 (ha.mono a.rels_sub) (fun hm => ?_) (.of_mem (hF s hs) hr)
      obtain ⟨k, hk⟩ := a.mem_states.1 hm
      exact out t (hT t ht ⟨_, a.sound (fun _ _ _ _ h hp => a.parent_mem h hp) hk⟩) hm
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨f, hff, h⟩ := h
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hT, hF⟩ := hf hc.1
        refine f.not_reached hc.2 (ha.mono fun r hr => q.flip_rels ▸ f.rels_sub r hr) (fun hm => ?_) (.of_mem (hT t ht) (hr.back (hk s hs)))
        -- The far walk came to a start over known links, so the near one came to a goal.
        obtain ⟨k, hk⟩ := f.mem_states.1 hm
        have h1 : Reach q.flip (· ∈ G.ledger.links) B s := ⟨_, f.sound (fun _ _ _ _ h hp => f.parent_mem h hp) hk⟩
        obtain ⟨u, hu, n, h2⟩ := (Reach.back_iff (W := (· ∈ G.ledger.links)) hA hB).2 ⟨s, hF s hs h1, h1⟩
        obtain ⟨k', hk', -⟩ := a.least h2
        exact out u hu (a.mem_states.2 ⟨k', hk'⟩)
      · simp at h

private theorem Answer.first_mem {starts : List State} (a : Answer G q starts) {t : State} (ht : t ∈ B) (hs : t ∈ a.states) :
    a.first B t ∈ B ∧ a.first B t ∈ a.states := by
  unfold first
  cases h : (a.nearest.map (·.1)).find? fun s => decide (s ∈ B) && decide (s ∈ a.states) with
  | none => exact ⟨ht, hs⟩
  | some u => simpa using List.find?_some h

/-- **The way that is shown starts in `A`, ends in `B`, and each step of it is a link that a source gave.** -/
theorem leads_way {t : State} {w : List (State × Link)} (h : leads G q A B near far = some (.way t w)) :
    t ∈ B ∧ ∃ s ∈ A, Chain q G.ledger s w t := by
  simp only [leads, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, haa, h⟩ := h
  split at h
  · next hf =>
    cases h
    have ⟨h1, h2⟩ := a.first_mem (List.mem_of_find?_eq_some hf) (by simpa using List.find?_some hf)
    obtain ⟨s, hs, hc, -⟩ := a.way_shortest h2
    exact ⟨h1, s, hs, hc⟩
  · split at h
    · cases h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨f, hf, h⟩ := h
      split at h <;> cases h

end Mitos
