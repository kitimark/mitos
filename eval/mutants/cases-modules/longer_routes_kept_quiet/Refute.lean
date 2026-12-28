import Mitos.Impl.Modules
import Mitos.Core.Spec.Modules.Obligation
import Mitos.Core.Spec.Modules.Examples

namespace Mitos.Refute
open Mitos Mitos.Modules Mitos.Modules.Examples

theorem routes_exact : ¬ RoutesExact Impl.Modules.routes := by
  intro h
  have hl : (Impl.Modules.routes Nat ss 3 1 1 1000).listed = some ⟨[direct], false⟩ := by
    simp only [Impl.Modules.routes, Impl.Modules.between, Impl.Modules.listed, Impl.Modules.left,
      Impl.Modules.acyclic_eq, Impl.Modules.reach_eq, Impl.Modules.setOf_eq, Impl.Modules.group_eq,
      Impl.Modules.dict_eq]
    decide +kernel
  exact short_lists_refused.1 (hl ▸ h Nat ss 3 1 1 1000 (by decide))

end Mitos.Refute
