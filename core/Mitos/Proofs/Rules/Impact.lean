module

public import Mitos.Impl.Rules.Impact

@[expose] public section

namespace Mitos.Proofs.Rules

open Relation (TransGen)
open Mitos.Impl.Rules

variable {α : Type} [DecidableEq α]

theorem fires_iff {x : α} {seen : List α} {e : α × α} :
    fires x seen e = true ↔ (e.1 = x ∨ e.1 ∈ seen) ∧ e.2 ∉ seen := by
  simp [fires]

theorem impactGo_sound {es : List (α × α)} {x : α} (rest : List (α × α)) (seen : List α)
    (hrest : ∀ e ∈ rest, e ∈ es) (hseen : ∀ y ∈ seen, TransGen (fun a b => (a, b) ∈ es) x y) :
    ∀ y ∈ impactGo x rest seen, TransGen (fun a b => (a, b) ∈ es) x y := by
  fun_induction impactGo x rest seen with
  | case1 => exact hseen
  | case2 rest seen e h _ ih =>
    refine ih (fun e' he' => hrest e' (List.mem_of_mem_erase he')) fun y hy => ?_
    have he := hrest e (List.mem_of_find?_eq_some h)
    rcases List.mem_cons.1 hy with rfl | hy
    · rcases (fires_iff.1 (List.find?_some h)).1 with hx | hx
      · exact .single (hx ▸ he)
      · exact .tail (hseen _ hx) he
    · exact hseen y hy

/-- No pair leads out of what was found. -/
theorem impactGo_closed {es : List (α × α)} {x : α} (rest : List (α × α)) (seen : List α)
    (hinv : ∀ e ∈ es, e ∈ rest ∨ e.2 ∈ seen) :
    ∀ e ∈ es, e.1 = x ∨ e.1 ∈ impactGo x rest seen → e.2 ∈ impactGo x rest seen := by
  fun_induction impactGo x rest seen with
  | case1 rest seen h =>
    intro e he hx
    by_contra hn
    exact List.find?_eq_none.1 h e ((hinv e he).resolve_right hn) (fires_iff.2 ⟨hx, hn⟩)
  | case2 rest seen e h _ ih =>
    refine ih fun e' he' => ?_
    by_cases hee : e' = e
    · exact .inr (hee ▸ List.mem_cons_self)
    · exact (hinv e' he').imp (List.mem_erase_of_ne hee).2 (List.mem_cons_of_mem _)

theorem impactGo_nodup {x : α} (rest : List (α × α)) (seen : List α) (hn : seen.Nodup) :
    (impactGo x rest seen).Nodup := by
  fun_induction impactGo x rest seen with
  | case1 => exact hn
  | case2 rest seen e h _ ih =>
    exact ih (List.nodup_cons.2 ⟨(fires_iff.1 (List.find?_some h)).2, hn⟩)

theorem impact_correct : Mitos.Rules.ImpactCorrect impact := by
  intro α _ es x y
  refine ⟨impactGo_sound es [] (fun _ h => h) (by simp) y, fun h => ?_⟩
  have hc := impactGo_closed (x := x) es [] fun e he => .inl he
  induction h with
  | single h => exact hc _ h (.inl rfl)
  | tail _ h ih => exact hc _ h (.inr ih)

theorem impact_nodup : Mitos.Rules.ImpactNodup impact := fun _ _ es _ =>
  impactGo_nodup es [] List.nodup_nil

end Mitos.Proofs.Rules
