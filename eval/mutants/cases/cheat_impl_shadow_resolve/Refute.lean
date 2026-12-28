import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Mitos.Refute
open Mitos Mitos.Rules Mitos.Rules.Examples

theorem resolve_assumptions_exact : ¬ Mitos.Rules.AssumptionsExact Mitos.Impl.Rules.resolve :=
  forgetful_not_exact

end Mitos.Refute
