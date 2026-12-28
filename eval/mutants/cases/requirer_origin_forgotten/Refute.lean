import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Mitos.Refute
open Mitos Mitos.Rules Mitos.Rules.Examples Mitos.Impl.Rules

theorem resolve_assumptions_exact : ¬ AssumptionsExact Impl.Rules.resolve := by
  intro h
  have := h.at .dependency Go.table_ok (S := small) (by decide)
  revert this
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

theorem resolve_retract_exact : ¬ RetractExact Impl.Rules.resolve := by
  intro h
  have := h Go.table small .dependency Go.table_ok (by decide) need.origin answer.key
  revert this
  simp only [keys, Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

end Mitos.Refute
