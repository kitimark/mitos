module

public import Mitos.Core.Spec.Rules

@[expose] public section

namespace Mitos.Rules

/-- The programs the core ships. -/
structure Programs where
  resolve : Resolver
  edges   : Table → Scan → List Edge
  impact  : Impact

/-- What the core owes, one constructor for each obligation. -/
inductive Obligation where
  | resolve_subjects_exact
  | resolve_sound
  | resolve_complete
  | resolve_assumptions_exact
  | resolve_status_honest
  | resolve_gaps_exact
  | resolve_stops_exact
  | resolve_unlinked_exact
  | resolve_answers_nodup
  | resolve_assumptions_nodup
  | resolve_reasons_nodup
  | edges_exact
  | edges_nodup
  | impact_correct
  | impact_nodup

def Obligation.Holds (p : Programs) : Obligation → Prop
  | .resolve_subjects_exact    => SubjectsExact p.resolve
  | .resolve_sound             => Sound p.resolve
  | .resolve_complete          => Complete p.resolve
  | .resolve_assumptions_exact => AssumptionsExact p.resolve
  | .resolve_status_honest     => StatusHonest p.resolve
  | .resolve_gaps_exact        => GapsExact p.resolve
  | .resolve_stops_exact       => StopsExact p.resolve
  | .resolve_unlinked_exact    => UnlinkedExact p.resolve
  | .resolve_answers_nodup     => AnswersNodup p.resolve
  | .resolve_assumptions_nodup => AssumptionsNodup p.resolve
  | .resolve_reasons_nodup     => ReasonsNodup p.resolve
  | .edges_exact               => EdgesExact p.resolve p.edges
  | .edges_nodup               => EdgesNodup p.edges
  | .impact_correct            => ImpactCorrect p.impact
  | .impact_nodup              => ImpactNodup p.impact

def Correct (p : Programs) : Prop := ∀ o : Obligation, o.Holds p

end Mitos.Rules
