module

public import Mitos.Core.Spec.Modules.Obligation
public import Mitos.Proofs.Modules.Routes
public import Mitos.Proofs.Modules.Steps

@[expose] public section

/-! The programs behind `mitos impact` and `mitos path` meet their spec. -/

namespace Mitos.Proofs

theorem modules_correct : Mitos.Modules.Correct ⟨Impl.Modules.steps, Impl.Modules.impact,
    Impl.Modules.repositories, Impl.Modules.routes, Impl.Modules.coverage⟩ := fun o => by
  cases o
  · exact Modules.steps_exact
  · exact Modules.impact_exact
  · exact Modules.impact_status
  · exact Modules.repositories_exact
  · exact Modules.routes_exact
  · exact Modules.routes_between
  · exact Modules.routes_sole
  · exact Modules.coverage_exact

end Mitos.Proofs
