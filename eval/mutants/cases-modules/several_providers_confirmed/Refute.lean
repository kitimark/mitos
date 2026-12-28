import Mitos.Impl.Modules
import Mitos.Core.Spec.Modules.Obligation
import Mitos.Core.Spec.Modules.Examples

namespace Mitos.Refute
open Mitos Mitos.Modules Mitos.Modules.Examples

/-- Two packages hold a module `Both`. -/
theorem steps_exact : ¬ StepsExact Impl.Modules.steps := by
  intro h
  have := h [app] scan app valid.1 valid.2 (by simp)
  revert this
  simp only [Impl.Modules.steps, Impl.Modules.built, Impl.Modules.whole, Impl.Modules.setOf_eq,
    Impl.Modules.known_eq]
  decide +kernel

end Mitos.Refute
