import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Mitos.Refute
open Mitos Mitos.Rules Mitos.Rules.Examples Mitos.Impl.Rules

def fs : Scan := { placed := [need, { sdk with origin := need.origin }] }

theorem resolve_assumptions_nodup : ¬ AssumptionsNodup Impl.Rules.resolve := by
  intro h
  have := h.at .dependency Go.table_ok (S := fs) (by decide)
  revert this
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

end Mitos.Refute
