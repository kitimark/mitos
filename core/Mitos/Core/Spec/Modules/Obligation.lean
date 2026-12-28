module

public import Mitos.Core.Spec.Modules

@[expose] public section

namespace Mitos.Modules

/-- The programs behind `mitos impact` and `mitos path`. -/
structure Programs where
  steps        : Stepper
  impact       : Impacter
  repositories : RepoImpacter
  routes       : Router
  coverage     : Coverer

/-- What they owe, one constructor for each obligation. -/
inductive Obligation where
  | steps_exact
  | impact_exact
  | impact_status
  | repositories_exact
  | routes_exact
  | routes_between
  | routes_sole
  | coverage_exact

def Obligation.Holds (p : Programs) : Obligation → Prop
  | .steps_exact        => StepsExact p.steps
  | .impact_exact       => ImpactExact p.impact
  | .impact_status      => ImpactStatus p.impact
  | .repositories_exact => RepositoriesExact p.repositories
  | .routes_exact       => RoutesExact p.routes
  | .routes_between     => RoutesBetween p.routes
  | .routes_sole        => RoutesSole p.routes
  | .coverage_exact     => CoverageExact p.coverage

def Correct (p : Programs) : Prop := ∀ o : Obligation, o.Holds p

end Mitos.Modules
