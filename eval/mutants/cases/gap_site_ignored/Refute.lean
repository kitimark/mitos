import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Mitos.Refute
open Mitos Mitos.Rules Mitos.Rules.Examples Mitos.Impl.Rules

def fs : Scan := { placed := [call 0, client, connection, workload 12 "prod" "shop" "shop.go", binding 14 "prod" "north",
  badBinding "test"] }

theorem resolve_gaps_exact : ¬ GapsExact Impl.Rules.resolve := by
  intro h
  have := h.at (.destination "prod") trace_ok (S := fs) (by decide)
  revert this
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

theorem resolve_status_honest : ¬ StatusHonest Impl.Rules.resolve := by
  intro h
  have := h.at (.destination "prod") trace_ok (S := fs) (by decide)
  revert this
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

end Mitos.Refute
