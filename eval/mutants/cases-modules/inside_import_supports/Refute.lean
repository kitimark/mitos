import Mitos.Impl.Modules
import Mitos.Core.Spec.Modules.Obligation
import Mitos.Core.Spec.Modules.Examples

namespace Mitos.Refute
open Mitos Mitos.Modules Mitos.Modules.Examples

/-- Import `1` leads from `y` to `y`. -/
theorem repositories_exact : ¬ RepositoriesExact Impl.Modules.repositories := by
  intro h
  have hm : ∃ m ∈ Impl.Modules.repositories between "x", m.node = "y" ∧ 1 ∈ m.supports := by
    simp only [Impl.Modules.repositories, Impl.Modules.impactBy, Impl.Modules.reach_eq,
      Impl.Modules.setOf_eq, Impl.Modules.group_eq, Impl.Modules.distinct_eq]
    decide +kernel
  obtain ⟨m, hm, hn, hs⟩ := hm
  have := ((h between "x").1.2.2.2 m hm).2.2.2 1
  rw [hn] at this
  exact absurd (this.1 hs) (by decide)

end Mitos.Refute
