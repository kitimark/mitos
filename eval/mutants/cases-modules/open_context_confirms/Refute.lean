import Mitos.Impl.Modules
import Mitos.Core.Spec.Modules.Obligation
import Mitos.Core.Spec.Modules.Examples

namespace Mitos.Refute
open Mitos Mitos.Modules Mitos.Modules.Examples

/-- `app`, when nothing says that its packages are all there. -/
def openApp : LeanProvider.Context := { app with complete := false }

def one : Rules.Scan where
  placed := [imports 0 "app/App/Use.lean" "App.Base"]
  incomplete := Rules.LeanImport.incomplete [openApp]

theorem steps_exact : ¬ StepsExact Impl.Modules.steps := by
  intro h
  have := h [openApp] one openApp (by decide) (by decide) (by simp)
  revert this
  simp only [Impl.Modules.steps, Impl.Modules.built, Impl.Modules.whole, Impl.Modules.setOf_eq,
    Impl.Modules.known_eq]
  decide +kernel

end Mitos.Refute
