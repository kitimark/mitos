import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Mitos.Refute
open Mitos Mitos.Rules Mitos.Rules.Examples Mitos.Impl.Rules

example : Impl.Rules.impact String edge.pairs "sdk" = ["web"] := by decide +kernel

/-- An edge whose requirement is bound in another repo. -/
def es : List (String × String) :=
  { edge with providingRepo := "orders", through := ["deploy"] }.pairs

theorem only_web {x y : String} (h : Relation.TransGen (fun a b => (a, b) ∈ es) x y) : y = "web" := by
  have step : ∀ a b, (a, b) ∈ es → b = "web" := by
    intro a b h
    simp only [es, Edge.pairs, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq] at h
    rcases h with h | h | h
    · exact h.2
    · exact h.2
    · cases h
  cases h with
  | single h => exact step _ _ h
  | tail _ h => exact step _ _ h

theorem impact_correct : ¬ ImpactCorrect Impl.Rules.impact := by
  intro h
  have := only_web ((h String es "orders" "deploy").mp (by decide +kernel))
  exact absurd this (by decide)

end Mitos.Refute
