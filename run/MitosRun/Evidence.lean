module

public import Mitos.Core.Spec.Rules.Evidence
public import Mitos.Impl.Rules.Lookup

@[expose] public section

/-!
`run/MitosRun/Evidence.lean`: the chains of the edges, read back from the ids that the edges store.
`Rules.chainOf` finds each observation of an edge with `List.find?`, so `Rules.evidence` costs the
number of edges times the number of observations. `evidence` looks them up in a map built once, and
`evidence_eq` proves that it is `Rules.evidence`, for any observations and any edges.
-/

namespace MitosRun

open Mitos
open Mitos.Impl.Rules (Lookup lookup lookup_eq)

/-- `Rules.chainOf`, by lookup. Of two observations with one id it gives the first, as `List.find?`
does. -/
def chainBy (byId : Lookup Nat) (k : Rules.Key) : Option (List Run.Placed) :=
  k.support.mapM fun i => (byId.get i).head?

theorem chainBy_eq (ps : List Run.Placed) :
    chainBy (lookup (some ·.id) ps) = Rules.chainOf ps := by
  funext k
  simp [chainBy, Rules.chainOf, lookup_eq, List.head?_filter]

/-- `Rules.evidence`, with the observations of each edge looked up. -/
def evidence (ps : List Run.Placed) (es : List Rules.Edge) : List Rules.Evidence :=
  let byId := lookup (some ·.id) ps
  es.filterMap fun e => (chainBy byId e.key).map (⟨e, ·⟩)

theorem evidence_eq (ps : List Run.Placed) (es : List Rules.Edge) :
    evidence ps es = Rules.evidence ps es := by
  simp only [evidence, Rules.evidence, chainBy_eq]

end MitosRun
