import Mitos.Impl.Modules
import Mitos.Core.Spec.Modules.Obligation
import Mitos.Core.Spec.Modules.Examples

namespace Mitos.Refute
open Mitos Mitos.Modules Mitos.Modules.Examples

/-- `docs/Note.lean` imports `App.Base`, and no library holds it. -/
theorem coverage_exact : ¬ CoverageExact Impl.Modules.coverage := by
  intro h
  have := h [app] scan [at_ "Base", note] app [at_ "Base"]
  revert this
  simp only [Impl.Modules.coverage, Impl.Modules.gaps, Impl.Modules.likely, Impl.Modules.headerRead,
    Impl.Modules.built, Impl.Modules.setOf_eq, Impl.Modules.distinct_eq,
    Impl.Modules.known_eq, List.map_cons, List.map_nil]
  decide +kernel

end Mitos.Refute
