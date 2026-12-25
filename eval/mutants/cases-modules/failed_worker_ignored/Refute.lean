import Mitos.Impl.Modules
import Mitos.Core.Spec.Modules.Obligation
import Mitos.Core.Spec.Modules.Examples

namespace Mitos.Refute
open Mitos Mitos.Modules Mitos.Modules.Examples

/-- `scan`, after the worker for imports failed on `Base`. -/
def failed : Rules.Scan :=
  { scan with skipped := [⟨"m", some "app/App/Base.lean", some ["lean.import"], none⟩] }

theorem coverage_exact : ¬ CoverageExact Impl.Modules.coverage := by
  intro h
  have := h [app] failed [] app []
  revert this
  simp only [Impl.Modules.coverage, Impl.Modules.gaps, Impl.Modules.likely, Impl.Modules.headerRead,
    Impl.Modules.built, Impl.Modules.setOf_eq, Impl.Modules.distinct_eq,
    Impl.Modules.known_eq, List.map_cons, List.map_nil]
  decide +kernel

end Mitos.Refute
