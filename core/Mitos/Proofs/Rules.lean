module

public import Mitos.Core.Spec.Rules.Obligation
public import Mitos.Proofs.Rules.Impact
public import Mitos.Proofs.Rules.Resolve

@[expose] public section

namespace Mitos.Proofs

theorem rules_correct : Mitos.Rules.Correct ⟨Impl.Rules.resolve, Impl.Rules.edges, Impl.Rules.impact⟩
  | .resolve_subjects_exact    => Rules.subjects_exact
  | .resolve_sound             => Rules.sound
  | .resolve_complete          => Rules.complete
  | .resolve_assumptions_exact => Rules.assumptions_exact
  | .resolve_status_honest     => Rules.status_honest
  | .resolve_gaps_exact        => Rules.gaps_exact
  | .resolve_stops_exact       => Rules.stops_exact
  | .resolve_unlinked_exact    => Rules.unlinked_exact
  | .resolve_answers_nodup     => Rules.answers_nodup
  | .resolve_assumptions_nodup => Rules.assumptions_nodup
  | .resolve_reasons_nodup     => Rules.reasons_nodup
  | .edges_exact               => Rules.edges_exact
  | .edges_nodup               => Rules.edges_nodup
  | .impact_correct            => Rules.impact_correct
  | .impact_nodup              => Rules.impact_nodup

end Mitos.Proofs
