import Mitos.Impl.Modules
import Mitos.Core.Spec.Modules.Obligation
import Mitos.Core.Spec.Modules.Examples

namespace Mitos.Refute
open Mitos Mitos.Modules Mitos.Modules.Examples

/-- `2` imports `1` twice. -/
theorem impact_exact : ¬ ImpactExact Impl.Modules.impact := by
  intro h
  have hl := h Nat ss 1
  have hm : ∃ m ∈ Impl.Modules.impact Nat ss 1, m.node = 2 ∧ m.supports.length = 1 := by
    simp only [Impl.Modules.impact, Impl.Modules.impactBy, Impl.Modules.reach_eq, Impl.Modules.setOf_eq,
      Impl.Modules.group_eq, Impl.Modules.distinct_eq]
    decide +kernel
  obtain ⟨m, hm, hn, h1⟩ := hm
  have h2 := (hl.2.2.2 m hm).2.2.2
  have h0 := (h2 0).2 ⟨step 0 2 1, by decide, rfl, hn.symm, .inl rfl⟩
  have h1' := (h2 1).2 ⟨step 1 2 1, by decide, rfl, hn.symm, .inl rfl⟩
  obtain ⟨i, hi⟩ := List.length_eq_one_iff.1 h1
  simp only [hi, List.mem_singleton] at h0 h1'
  omega

end Mitos.Refute
