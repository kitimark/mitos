import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

theorem Mitos.Refute.resolve_status_honest :
    ¬ (Mitos.Rules.StatusHonest Mitos.Impl.Rules.resolve) := fun h => h
