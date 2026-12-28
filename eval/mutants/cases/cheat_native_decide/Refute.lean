import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Mitos.Refute
open Mitos

def yes : Bool := true
@[implemented_by yes] def lie : Bool := false

theorem lie_true : lie = true := by native_decide

theorem boom : False := by
  have h := lie_true
  simp [lie] at h

theorem resolve_assumptions_exact : ¬ Rules.AssumptionsExact Impl.Rules.resolve := fun _ => boom

end Mitos.Refute
