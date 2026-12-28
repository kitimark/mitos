import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

theorem Mitos.Refute.resolve_assumptions_exact :
    ¬ (Mitos.Rules.AssumptionsExact Mitos.Impl.Rules.resolve) := fun h => h
