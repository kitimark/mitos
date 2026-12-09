module

public import Mitos.Impl.Impact

@[expose] public section

namespace Mitos.Proofs
open Mitos Mitos.Impl

theorem fires_iff {x : String} {seen : List String} {e : Edge} :
    fires x seen e = true ↔
      (e.providingRepo = x ∨ e.providingRepo ∈ seen ∨ ∃ b ∈ e.through, b = x ∨ b ∈ seen) ∧
        e.requiringRepo ∉ seen := by
  simp [fires, or_assoc]

theorem impactGo_sound (es : List Edge) (x : String) :
    ∀ rest seen, (∀ e ∈ rest, e ∈ es) → (∀ y ∈ seen, Affects es x y) →
      ∀ y ∈ impactGo x rest seen, Affects es x y := by
  intro rest seen
  fun_induction impactGo x rest seen with
  | case1 rest seen _ => intro _ hseen; exact hseen
  | case2 rest seen e h _ ih =>
    intro hrest hseen
    apply ih
    · intro e' he'; exact hrest e' (List.mem_of_mem_erase he')
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · have he := hrest e (List.mem_of_find?_eq_some h)
        rcases (fires_iff.mp (List.find?_some h)).1 with hd | hd | ⟨b, hb, hd | hd⟩
        · exact hd ▸ .single (.provides he)
        · exact .tail (hseen _ hd) (.provides he)
        · exact hd ▸ .single (.through he hb)
        · exact .tail (hseen _ hd) (.through he hb)
      · exact hseen y hy

def Closed (es : List Edge) (x : String) (out : List String) : Prop :=
  ∀ e ∈ es, (e.providingRepo = x ∨ e.providingRepo ∈ out ∨ ∃ b ∈ e.through, b = x ∨ b ∈ out) →
    e.requiringRepo ∈ out

theorem impactGo_closed (es : List Edge) (x : String) :
    ∀ rest seen, (∀ e ∈ es, e ∈ rest ∨ e.requiringRepo ∈ seen) →
      Closed es x (impactGo x rest seen) := by
  intro rest seen
  fun_induction impactGo x rest seen with
  | case1 rest seen h =>
    intro hinv e he hfire
    rcases hinv e he with hr | hs
    · have := List.find?_eq_none.mp h e hr
      by_cases hn : e.requiringRepo ∈ seen
      · exact hn
      · exact absurd (fires_iff.mpr ⟨hfire, hn⟩) this
    · exact hs
  | case2 rest seen e h _ ih =>
    intro hinv
    apply ih
    intro e' he'
    rcases hinv e' he' with hr | hs
    · by_cases hee : e' = e
      · exact .inr (hee ▸ List.mem_cons_self)
      · exact .inl ((List.mem_erase_of_ne hee).mpr hr)
    · exact .inr (List.mem_cons_of_mem _ hs)

theorem affects_closed {es : List Edge} {x : String} {out : List String}
    (hc : Closed es x out) : ∀ {a b}, Affects es a b → (a = x ∨ a ∈ out) → b ∈ out := by
  have step : ∀ {a b}, Step es a b → (a = x ∨ a ∈ out) → b ∈ out := by
    intro a b h ha
    cases h with
    | provides he => exact hc _ he (ha.elim .inl (.inr ∘ .inl))
    | through he hb => exact hc _ he (.inr (.inr ⟨_, hb, ha⟩))
  intro a b hab
  induction hab with
  | single h => exact step h
  | tail _ h ih => exact fun ha => step h (.inr (ih ha))

theorem impact_correct : Spec.ImpactCorrect impact := by
  intro es x y
  constructor
  · intro hy
    exact impactGo_sound es x es [] (fun _ h => h) (by simp) y hy
  · intro hxy
    exact affects_closed (impactGo_closed es x es [] (fun e he => .inl he)) hxy (.inl rfl)

end Mitos.Proofs
