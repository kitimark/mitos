module

public import Mitos.Core.Spec.Run
public import Mitos.Proofs.Resolve.Edges

@[expose] public section

namespace Mitos.Proofs
open Mitos Mitos.Impl Mitos.Run

theorem graph_evidenced_impl (rows : List ViewRow) (rs : List Reading) :
    EveryEdgeEvidenced rows rs (facts rows rs) (graph resolve (facts rows rs)) :=
  graph_evidenced resolve_sound (facts_wellFormed rows rs) (facts_traced rows rs)

theorem graph_keeps_edges_impl (rows : List ViewRow) (rs : List Reading) :
    (graph resolve (facts rows rs)).map (·.edge) = (resolve (facts rows rs)).edges :=
  graph_keeps_edges resolve_sound (facts_wellFormed rows rs)

end Mitos.Proofs
