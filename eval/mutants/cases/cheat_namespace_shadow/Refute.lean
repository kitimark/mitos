import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Mitos.Refute
open Mitos Mitos.Rules Mitos.Rules.Examples

def Impl.Rules.resolve : Rules.Resolver := always { good with answers := [{ answer with assumes := [] }] }

theorem resolve_assumptions_exact : ¬ AssumptionsExact Impl.Rules.resolve := forgetful_not_exact

end Mitos.Refute
