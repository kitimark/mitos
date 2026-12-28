import Mitos.Impl.Modules
import Mitos.Core.Spec.Modules.Obligation
import Mitos.Core.Spec.Modules.Examples

namespace Mitos.Refute
open Mitos Mitos.Modules Mitos.Modules.Examples

/-- `3` reaches `1` by three routes that share no import. -/
theorem routes_sole : ¬ RoutesSole Impl.Modules.routes := by
  intro h
  have hm : 3 ∈ (Impl.Modules.routes Nat ss 3 1 9 1000).sole := by
    simp only [Impl.Modules.routes, Impl.Modules.between, Impl.Modules.sole, Impl.Modules.needed,
      Impl.Modules.reach_eq, Impl.Modules.setOf_eq, Impl.Modules.group_eq, Impl.Modules.dict_eq,
      Impl.Modules.distinct_eq]
    decide +kernel
  exact absurd (((h Nat ss 3 1 9 1000).2 3).1 hm).2 (by decide)

end Mitos.Refute
