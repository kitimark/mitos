module

public import Mitos.Core.Spec.Rules.Obligation
public import Mitos.Proofs.Rules.Impact
public import Mitos.Proofs.Rules.Indexed
public import Mitos.Proofs.Rules.Resolve

@[expose] public section

namespace Mitos.Proofs

/-- The obligations hold of the plain resolver. -/
theorem Rules.Plain.correct :
    Mitos.Rules.Correct ⟨Rules.Plain.resolve, Rules.Plain.edges, Impl.Rules.impact⟩
  | .resolve_subjects_exact    => Rules.Plain.subjects_exact
  | .resolve_sound             => Rules.Plain.sound
  | .resolve_complete          => Rules.Plain.complete
  | .resolve_assumptions_exact => Rules.Plain.assumptions_exact
  | .resolve_status_honest     => Rules.Plain.status_honest
  | .resolve_gaps_exact        => Rules.Plain.gaps_exact
  | .resolve_stops_exact       => Rules.Plain.stops_exact
  | .resolve_unlinked_exact    => Rules.Plain.unlinked_exact
  | .resolve_answers_nodup     => Rules.Plain.answers_nodup
  | .resolve_assumptions_nodup => Rules.Plain.assumptions_nodup
  | .resolve_reasons_nodup     => Rules.Plain.reasons_nodup
  | .edges_exact               => Rules.Plain.edges_exact
  | .edges_nodup               => Rules.Plain.edges_nodup
  | .impact_correct            => Rules.impact_correct
  | .impact_nodup              => Rules.impact_nodup

/-- So they hold of the one that runs. -/
theorem rules_correct :
    Mitos.Rules.Correct ⟨Impl.Rules.resolve, Impl.Rules.edges, Impl.Rules.impact⟩ := by
  rw [Rules.resolve_eq, Rules.edges_eq]
  exact Rules.Plain.correct

end Mitos.Proofs
