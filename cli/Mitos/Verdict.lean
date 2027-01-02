module

public import Mitos.Sound

@[expose] public section

/-!
# Whether a rule holds
-/

namespace Mitos
open Std

inductive Verdict where
  | holds | broken | unknown
  deriving DecidableEq, Repr

namespace Answer
variable {G : Graph} {q : Query} {starts : List State} (a : Answer G q starts) {W : World}

def never (bad : State → Bool) : Verdict :=
  if a.states.any bad then .broken else if a.complete then .holds else .unknown

def must (good : State → Bool) : Verdict :=
  if a.states.any good then .holds else if a.complete then .broken else .unknown

/-- **If "never" holds, no way through the code comes to a bad state.** -/
theorem never_holds {bad} (hv : a.never bad = .holds) (ha : Accounted G.ledger a.rels W) :
    ∀ s, Reach q W starts s → bad s = false := by
  intro s r
  unfold never at hv
  split at hv
  · cases hv
  · next hn =>
    split at hv
    · next hc =>
      simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hn
      refine hn s (Classical.byContradiction fun h => a.not_reached hc ha h r)
    · cases hv

/-- **If "must" is broken, no way through the code comes to a good state.** -/
theorem must_broken {good} (hv : a.must good = .broken) (ha : Accounted G.ledger a.rels W) :
    ∀ s, Reach q W starts s → good s = false := by
  intro s r
  unfold must at hv
  split at hv
  · cases hv
  · next hn =>
    split at hv
    · next hc =>
      simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hn
      refine hn s (Classical.byContradiction fun h => a.not_reached hc ha h r)
    · cases hv

/-- "Broken" and "holds" by a way need only the links that are on ways. -/
theorem found {p : State → Bool} (h : a.states.any p = true)
    (hW : ∀ (t : State) (k : Mark) s l, a.marks[t]? = some k → k.parent = some (s, l) → W l) :
    ∃ s, Reach q W starts s ∧ p s = true := by
  obtain ⟨s, hs, hp⟩ := List.any_eq_true.1 h
  obtain ⟨k, hk⟩ := a.mem_states.1 hs
  exact ⟨s, ⟨_, a.sound hW hk⟩, hp⟩

end Answer

end Mitos
