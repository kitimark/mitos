import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Mitos.Refute
open Mitos Mitos.Rules Mitos.Rules.Examples Mitos.Impl.Rules

example : Impl.Rules.impact String edge.pairs "sdk" = ["web"] := by decide +kernel

/-- Two repos stand between. -/
def es : List (String × String) :=
  { edge with providingRepo := "orders", through := ["deploy", "mesh"] }.pairs

theorem impact_correct : ¬ ImpactCorrect Impl.Rules.impact := by
  intro h
  have := (h String es "mesh" "web").mpr (.single (by decide))
  exact absurd this (by decide +kernel)

end Mitos.Refute
