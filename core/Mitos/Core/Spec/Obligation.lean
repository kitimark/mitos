module

public import Mitos.Core.Spec.Resolve

@[expose] public section

namespace Mitos.Spec

/-- The programs the core ships. -/
structure Programs where
  resolve : Resolver
  impact  : List Edge → String → List String

/-- What the core owes, one constructor for each obligation. -/
inductive Obligation where
  | resolve_sound
  | resolve_complete
  | resolve_unresolved_exact
  | resolve_assumptions_exact
  | resolve_status_honest
  | resolve_edges_nodup
  | resolve_unresolved_nodup
  | resolve_assumptions_nodup
  | impact_correct
  | impact_nodup

def Obligation.Holds (p : Programs) : Obligation → Prop
  | .resolve_sound             => Sound p.resolve
  | .resolve_complete          => Complete p.resolve
  | .resolve_unresolved_exact  => UnresolvedExact p.resolve
  | .resolve_assumptions_exact => AssumptionsExact p.resolve
  | .resolve_status_honest     => StatusHonest p.resolve
  | .resolve_edges_nodup       => EdgesNodup p.resolve
  | .resolve_unresolved_nodup  => UnresolvedNodup p.resolve
  | .resolve_assumptions_nodup => AssumptionsNodup p.resolve
  | .impact_correct            => ImpactCorrect p.impact
  | .impact_nodup              => ImpactNodup p.impact

def Correct (p : Programs) : Prop := ∀ o : Obligation, o.Holds p

end Mitos.Spec
