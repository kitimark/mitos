import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Mitos.Refute
open Mitos Mitos.Rules Mitos.Rules.Examples Mitos.Impl.Rules

theorem impact_nodup : ¬ ImpactNodup Impl.Rules.impact := by
  intro h
  have := h String [("a", "b"), ("a", "b")] "a"
  revert this
  decide +kernel

end Mitos.Refute
