import Mitos.Core.Respond.Examples
import Mitos.Impl.Respond

namespace Mitos.Refute
open Mitos Mitos.Query Mitos.Respond Mitos.Respond.Examples Mitos.Snapshot.Examples

def req : Request := ⟨"sha256:00", .providers, allScopes⟩

theorem answers : ∃ r, Impl.Respond.respond Go.view small req = .result r := by
  have hm : Impl.Respond.missing Go.view small = [] := by decide +kernel
  have hq : Takes req := by decide
  exact ⟨_, by simp only [Impl.Respond.respond, hq, not_true_eq_false, ite_false, hm]; rfl⟩

theorem respond_refuses : ¬ RespondRefuses Impl.Respond.respond := fun h =>
  small_refused ((h Go.view small req small_ok.1 (Go.view_ok _)).2.2.2 answers).2

end Mitos.Refute
