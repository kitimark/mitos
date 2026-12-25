import Mitos.Impl.Modules
import Mitos.Core.Spec.Modules.Obligation
import Mitos.Core.Spec.Modules.Examples

namespace Mitos.Refute
open Mitos Mitos.Modules Mitos.Modules.Examples

/-- `2` imports `1` twice, so `3` has a second route through it. -/
theorem routes_exact : ¬ RoutesExact Impl.Modules.routes := by
  intro h
  have hl : (Impl.Modules.routes Nat ss 3 1 2 1000).listed.map (·.routes.length) = some 2 := by
    simp only [Impl.Modules.routes, Impl.Modules.between, Impl.Modules.listed, Impl.Modules.left,
      Impl.Modules.acyclic_eq, Impl.Modules.reach_eq, Impl.Modules.setOf_eq, Impl.Modules.group_eq,
      Impl.Modules.dict_eq]
    decide +kernel
  obtain ⟨l, hl, h2⟩ := Option.map_eq_some_iff.1 hl
  have hr := ((h Nat ss 3 1 2 1000 (by decide)).2 l hl).2.1
  have : [first, second, direct] ⊆ l.routes := fun r hr' =>
    (hr r).2 ((show ∀ r ∈ [first, second, direct], IsRoute ss 3 1 r ∧ r.length ≤ 2 by decide) r hr')
  have := (List.Nodup.subperm (by decide) this).length_le
  simp only [h2, List.length_cons, List.length_nil] at this
  omega

end Mitos.Refute
