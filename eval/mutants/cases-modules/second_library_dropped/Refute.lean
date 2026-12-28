import Mitos.Impl.Modules
import Mitos.Core.Spec.Modules.Obligation
import Mitos.Core.Spec.Modules.Examples

namespace Mitos.Refute
open Mitos Mitos.Modules Mitos.Modules.Examples

/-- Two libraries of one package hold `App.Base`. -/
def two : LeanProvider.Context where
  name := "two"
  packages := [⟨"app", .toml, [lib "app" "App", { lib "app" "App" with name := "Other" }], []⟩]
  complete := true
  files := [at_ "Base", at_ "Use"]

def one : Rules.Scan where
  placed := [imports 0 "app/App/Use.lean" "App.Base"]
  incomplete := Rules.LeanImport.incomplete [two]

theorem steps_exact : ¬ StepsExact Impl.Modules.steps := by
  intro h
  have := h [two] one two (by decide) (by decide) (by simp)
  revert this
  simp only [Impl.Modules.steps, Impl.Modules.built, Impl.Modules.whole, Impl.Modules.setOf_eq,
    Impl.Modules.known_eq]
  decide +kernel

end Mitos.Refute
