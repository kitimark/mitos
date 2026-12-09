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

/-- Through the real resolver, `Run.Examples.chainReadings` gives the one bound edge of
`Spec.Chains.chain` with its chain, so `graph_evidenced_impl` does not hold only because a graph
is empty. -/
theorem graph_resolve_chain :
    admit Examples.chainReadings = Spec.Chains.chain ∧
      (graph resolve (admit Examples.chainReadings)).map
          (fun x => (x.edge.key, x.edge.through, x.chain)) =
        [(.bound 0 1 2, ["deploy"],
          Chain.bound Spec.Chains.needDb Spec.Chains.bindDb Spec.Chains.provDb)] := by
  decide

/-- A requirement, a reading whose span runs past its file's end, and a provision. All ASCII. -/
def gapReadings : List Reading :=
  [ { repo := "web", rev := "a1", path := "go.mod", text := "require sdk", origin := .extractor "GoMod"
      mark := { kind := .requires, identKind := "go-module", span := ⟨8, 3⟩, scope := .runtime } },
    { repo := "web", rev := "a1", path := "go.mod", text := "require sdk", origin := .extractor "GoMod"
      mark := { kind := .requires, identKind := "go-module", span := ⟨8, 9⟩, scope := .runtime } },
    { repo := "sdk", rev := "b2", path := "go.mod", text := "module sdk", origin := .extractor "GoMod"
      mark := { kind := .provides, identKind := "go-module", span := ⟨7, 3⟩, scope := .runtime } } ]

/-- The refused reading leaves a gap in the ids, and the real resolver's edge finds its chain by
id, not by position. -/
theorem graph_resolve_gap :
    (admit gapReadings).map (·.id) = [0, 2] ∧
      (graph resolve (admit gapReadings)).map
          (fun x => (x.edge.key, x.chain.requirement.id, x.chain.provision.id)) =
        [(.direct 0 2, 0, 2)] := by
  decide

end Mitos.Proofs
