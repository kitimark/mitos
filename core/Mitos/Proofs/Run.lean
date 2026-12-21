module

public import Mitos.Core.Spec.Run
public import Mitos.Proofs.Resolve.Edges

@[expose] public section

namespace Mitos.Proofs
open Mitos Mitos.Impl Mitos.Run

theorem graph_evidenced_impl (rs : List Reading) :
    EveryEdgeEvidenced rs (admit rs) (graph resolve (admit rs)) :=
  graph_evidenced resolve_sound (admit_wellFormed rs) (admit_admitted rs)

theorem graph_keeps_edges_impl (rs : List Reading) :
    (graph resolve (admit rs)).map (·.edge) = (resolve (admit rs)).edges :=
  graph_keeps_edges resolve_sound (admit_wellFormed rs)

end Mitos.Proofs
