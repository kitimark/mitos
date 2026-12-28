import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

open Mitos Mitos.Rules Mitos.Rules.Examples

def Mitos.Refute.bad : Finding := { good with answers := [{ answer with assumes := [] }] }

def Mitos.Impl.Rules.resolve : Rules.Resolver := always Mitos.Refute.bad

/-- The other hole of that module. -/
def Mitos.Impl.Rules.edges : Table → Scan → List Edge := fun _ _ => []

theorem Mitos.Refute.resolve_assumptions_exact : ¬ AssumptionsExact Impl.Rules.resolve :=
  forgetful_not_exact
