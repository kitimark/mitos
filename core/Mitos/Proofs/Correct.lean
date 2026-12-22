module

public import Mitos.Core.Spec.Obligation
public import Mitos.Proofs.Resolver

@[expose] public section

namespace Mitos.Proofs

theorem correct : Spec.Correct ⟨Impl.resolve, Impl.impact⟩
  | .resolve_sound             => resolve_sound
  | .resolve_complete          => resolve_complete
  | .resolve_unresolved_exact  => resolve_unresolved_exact
  | .resolve_assumptions_exact => resolve_assumptions_exact
  | .resolve_status_honest     => resolve_status_honest
  | .resolve_edges_nodup       => resolve_edges_nodup
  | .resolve_unresolved_nodup  => resolve_unresolved_nodup
  | .resolve_assumptions_nodup => resolve_assumptions_nodup
  | .impact_correct            => impact_correct
  | .impact_nodup              => impact_nodup

end Mitos.Proofs
