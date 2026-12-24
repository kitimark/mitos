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

/-- Each edge has its whole chain among the observations and says what that chain says. -/
def coherent (ps : List Run.Placed) (es : List Rules.Edge) : Bool :=
  let byId := lookup (some ·.id) ps
  es.all fun e => (chainBy byId e.key).any fun c => decide (e.Shows c)

theorem coherent_iff {ps : List Run.Placed} {es : List Rules.Edge} :
    coherent ps es = true ↔ ∀ e ∈ es, ∃ c, Rules.chainOf ps e.key = some c ∧ e.Shows c := by
  simp only [coherent, chainBy_eq, List.all_eq_true, Option.any_eq_true, decide_eq_true_eq]

/-- So no edge of a coherent list is without its evidence. -/
theorem evidence_edges {ps : List Run.Placed} {es : List Rules.Edge} (h : coherent ps es = true) :
    (evidence ps es).map (·.edge) = es := by
  rw [evidence_eq, Rules.evidence, List.map_filterMap, ← List.filterMap_some (l := es),
    List.filterMap_filterMap]
  refine List.filterMap_congr rfl fun e he => ?_
  obtain ⟨c, hc, -⟩ := coherent_iff.1 h e he
  simp [hc]

end MitosRun
