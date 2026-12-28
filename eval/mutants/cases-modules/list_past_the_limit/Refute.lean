import Mitos.Impl.Modules
import Mitos.Core.Spec.Modules.Obligation
import Mitos.Core.Spec.Modules.Examples

namespace Mitos.Refute
open Mitos Mitos.Modules Mitos.Modules.Examples

/-- Three routes lead from `3` to `1`. -/
theorem routes_exact : ¬ RoutesExact Impl.Modules.routes := by
  intro h
  have hn := (h Nat ss 3 1 2 2 (by decide)).1.2
    ⟨[first, second, direct], by decide, by decide, by decide⟩
  revert hn
  simp only [Impl.Modules.routes, Impl.Modules.between, Impl.Modules.listed, Impl.Modules.left,
    Impl.Modules.acyclic_eq, Impl.Modules.reach_eq, Impl.Modules.setOf_eq, Impl.Modules.group_eq,
    Impl.Modules.dict_eq]
  decide +kernel

end Mitos.Refute
