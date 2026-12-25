import Mitos.Impl.Modules
import Mitos.Core.Spec.Modules.Obligation
import Mitos.Core.Spec.Modules.Examples

namespace Mitos.Refute
open Mitos Mitos.Modules Mitos.Modules.Examples

/-- The one import of `7` can mean two files. -/
theorem impact_status : ¬ ImpactStatus Impl.Modules.impact := by
  intro h
  have hm : ∃ m ∈ Impl.Modules.impact Nat ss 1, m.node = 7 ∧ m.status = .confirmed := by
    simp only [Impl.Modules.impact, Impl.Modules.impactBy, Impl.Modules.reach_eq, Impl.Modules.setOf_eq,
      Impl.Modules.group_eq, Impl.Modules.distinct_eq]
    decide +kernel
  obtain ⟨m, hm, hn, hs⟩ := hm
  have := (h Nat ss 1 m hm).1 hs
  rw [hn] at this
  exact absurd this (by decide)

end Mitos.Refute
