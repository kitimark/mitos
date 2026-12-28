import Mitos.Impl.Modules
import Mitos.Core.Spec.Modules.Obligation
import Mitos.Core.Spec.Modules.Examples

namespace Mitos.Refute
open Mitos Mitos.Modules Mitos.Modules.Examples

/-- Nothing imports `6`. -/
theorem impact_exact : ¬ ImpactExact Impl.Modules.impact := fun h =>
  absurd (((h Nat ss 6).2.2.1 6).1 (by simp [Impl.Modules.impact])) (by decide)

end Mitos.Refute
