import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

open Mitos Mitos.Rules Mitos.Rules.Examples

def Mitos.Refute.bad : Finding := { good with answers := [{ answer with assumes := [] }] }

theorem Mitos.Refute.resolve_assumptions_exact : ¬ AssumptionsExact Impl.Rules.resolve := by
  have : Impl.Rules.resolve = always Mitos.Refute.bad := rfl
  rw [this]
  exact forgetful_not_exact
