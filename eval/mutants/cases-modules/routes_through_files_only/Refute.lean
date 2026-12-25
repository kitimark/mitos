import Mitos.Impl.Modules
import Mitos.Core.Spec.Modules.Obligation
import Mitos.Core.Spec.Modules.Examples

namespace Mitos.Refute
open Mitos Mitos.Modules Mitos.Modules.Examples

/-- `z` imports a file of `y` that does not need `x`. -/
theorem repositories_exact : ¬ RepositoriesExact Impl.Modules.repositories := by
  intro h
  have := ((h between "x").1.2.2.1 "z").2 (by decide)
  revert this
  simp only [Impl.Modules.repositories, Impl.Modules.impactBy, Impl.Modules.reach_eq,
    Impl.Modules.setOf_eq, Impl.Modules.group_eq, Impl.Modules.distinct_eq]
  decide +kernel

end Mitos.Refute
