module

public import Mitos.Answer

@[expose] public section

/-!
# Wiring that a project writes, and rules about it

An extension names its relations and says how they join. It adds no proof: what holds here holds for any rows.
-/

set_option autoImplicit false

namespace Mitos

/-- "From a `source`, follow `rel` to a `target`." With `back`, the link points the other way: an operation
leads to the code that serves it. -/
structure Wire where
  source : String
  rel : String
  back : Bool := false
  target : String
  deriving DecidableEq, Repr

def Wire.step (w : Wire) : Step :=
  ⟨w.source, w.rel, if w.back then .dst else .src, [.var 0], w.target, [.far 0]⟩

def Wire.flip (w : Wire) : Wire := ⟨w.target, w.rel, !w.back, w.source⟩

/-- What a name leads to. -/
def onward (ws : List Wire) : Steps := ws.map Wire.step

/-- What leads to a name. -/
def backward (ws : List Wire) : Steps := ws.map (·.flip.step)

/-- Where a walk over wires stands: a kind of thing, and its name. -/
def spot (point name : String) : State := ⟨point, [name]⟩

/-- A reader of an extension gives each end one name. -/
def Plain (W : World) : Prop := ∀ l, W l → ∃ a b, l.src = [a] ∧ l.dst = [b]

theorem Wire.hop_iff {ws : List Wire} {W : World} (hW : Plain W) {p q a b : String} {l : Link} :
    IsHop (onward ws) W ⟨spot p a, l, spot q b⟩ ↔
      W l ∧ ∃ w ∈ ws, w.source = p ∧ w.target = q ∧ l.rel = w.rel ∧
        (if w.back then l.dst = [a] ∧ l.src = [b] else l.src = [a] ∧ l.dst = [b]) := by
  constructor
  · rintro ⟨hl, st, hst, hp, hf, he⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hst
    obtain ⟨x, y, hx, hy⟩ := hW l hl
    refine ⟨hl, w, hw, hp, ?_⟩
    cases hb : w.back <;>
      simp_all [Wire.step, Link.fits, Step.ask, Step.next, Term.eval, Link.near, Link.far, spot]
  · rintro ⟨hl, w, hw, hp, hq, hr, he⟩
    refine ⟨hl, w.step, List.mem_map.2 ⟨w, hw, rfl⟩, hp, ?_⟩
    cases hb : w.back <;>
      simp_all [Wire.step, Link.fits, Step.ask, Step.next, Term.eval, Link.near, Link.far, spot]

theorem Wire.hop_flip {ws : List Wire} {W : World} (hW : Plain W) {p q a b : String} {l : Link} :
    IsHop (backward ws) W ⟨spot q b, l, spot p a⟩ ↔ IsHop (onward ws) W ⟨spot p a, l, spot q b⟩ := by
  have hb : backward ws = onward (ws.map Wire.flip) := by simp [backward, onward]
  rw [hb, hop_iff hW, hop_iff hW]
  constructor
  · rintro ⟨hl, _, hm, hp, hq, hr, he⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hm
    exact ⟨hl, w, hw, hq, hp, hr, by cases h : w.back <;> simp_all [Wire.flip]⟩
  · rintro ⟨hl, w, hw, hp, hq, hr, he⟩
    exact ⟨hl, w.flip, List.mem_map.2 ⟨w, hw, rfl⟩, hq, hp, hr, by cases h : w.back <;> simp_all [Wire.flip]⟩

/-! ### Rules -/

inductive Verdict where
  | holds | broken | unknown
  deriving DecidableEq, Repr

/-- "It never reaches these." An open answer cannot say that. -/
def Answer.never (a : Answer) (bad : State → Bool) : Verdict :=
  if a.states.any bad then .broken else if a.complete then .holds else .unknown

/-- "It reaches one of these." -/
def Answer.must (a : Answer) (good : State → Bool) : Verdict :=
  if a.states.any good then .holds else if a.complete then .broken else .unknown

section
variable {L : Ledger} {T : Steps} {start : State} {n : Nat} {a : Answer} {W : World}

theorem never_holds {bad : State → Bool} (h : ask L T start n = some a) (hv : a.never bad = .holds)
    (hs : InScope L W) (ha : ∀ x ∈ a.leansOn L T, Accounted L W x) :
    ∀ s, Reach T W start s → bad s = false := by
  intro s hr
  simp only [Answer.never] at hv
  split at hv
  · cases hv
  · rename_i hn
    split at hv
    · rename_i hc
      have := (ask_complete h hc hs ha).1 s hr
      simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hn
      exact hn s this
    · cases hv

theorem never_broken {bad : State → Bool} (h : ask L T start n = some a) (hv : a.never bad = .broken)
    (hW : ∀ x ∈ a.hops, W x.link) : ∃ s, Reach T W start s ∧ bad s = true := by
  simp only [Answer.never] at hv
  split at hv
  · rename_i hn
    obtain ⟨s, hs, hb⟩ := List.any_eq_true.1 hn
    exact ⟨s, (ask_sound h hW).1 s hs, hb⟩
  · split at hv <;> cases hv

theorem must_holds {good : State → Bool} (h : ask L T start n = some a) (hv : a.must good = .holds)
    (hW : ∀ x ∈ a.hops, W x.link) : ∃ s, Reach T W start s ∧ good s = true := by
  simp only [Answer.must] at hv
  split at hv
  · rename_i hn
    obtain ⟨s, hs, hb⟩ := List.any_eq_true.1 hn
    exact ⟨s, (ask_sound h hW).1 s hs, hb⟩
  · split at hv <;> cases hv

theorem must_broken {good : State → Bool} (h : ask L T start n = some a) (hv : a.must good = .broken)
    (hs : InScope L W) (ha : ∀ x ∈ a.leansOn L T, Accounted L W x) :
    ∀ s, Reach T W start s → good s = false := by
  intro s hr
  simp only [Answer.must] at hv
  split at hv
  · cases hv
  · rename_i hn
    split at hv
    · rename_i hc
      have := (ask_complete h hc hs ha).1 s hr
      simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hn
      exact hn s this
    · cases hv
end

end Mitos
