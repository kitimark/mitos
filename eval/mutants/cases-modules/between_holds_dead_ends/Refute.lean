import Mitos.Impl.Modules
import Mitos.Core.Spec.Modules.Obligation
import Mitos.Core.Spec.Modules.Examples

namespace Mitos.Refute
open Mitos Mitos.Modules Mitos.Modules.Examples

/-- `7` can import `8`, which leads nowhere. -/
theorem routes_between : ¬ RoutesBetween Impl.Modules.routes := by
  intro h
  have hm : step 7 7 8 .inferred ∈ (Impl.Modules.routes Nat ss 7 1 9 1000).between := by
    simp only [Impl.Modules.routes, Impl.Modules.between, Impl.Modules.reach_eq, Impl.Modules.setOf_eq]
    decide +kernel
  exact absurd (((h Nat ss 7 1 9 1000).2 _).1 hm) (by decide)

end Mitos.Refute
