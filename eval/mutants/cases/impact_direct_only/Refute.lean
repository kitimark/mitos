import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Mitos.Refute
open Mitos Mitos.Rules Mitos.Rules.Examples Mitos.Impl.Rules

theorem impact_correct : ¬ ImpactCorrect Impl.Rules.impact := by
  intro h
  have := (h String [("a", "b"), ("b", "c")] "a" "c").mpr (Relation.TransGen.tail (b := "b") (.single (by decide)) (by decide))
  exact absurd this (by decide +kernel)

end Mitos.Refute
