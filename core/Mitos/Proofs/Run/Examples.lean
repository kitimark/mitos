module

public import Mitos.Proofs.Run
public import Mitos.Core.Spec.Run.Examples

@[expose] public section

/-! `Impl.resolve` on the readings of `Mitos.Core.Spec.Run.Examples`. They sit apart from
`Mitos.Proofs.Run` so that `run/` does not load the resolver examples (#595). -/

namespace Mitos.Proofs
open Mitos Mitos.Impl Mitos.Run

theorem graph_resolve_chain :
    admit Examples.chainReadings = Spec.Chains.chain ∧
      (graph resolve (admit Examples.chainReadings)).map
          (fun x => (x.edge.key, x.edge.through, x.chain)) =
        [(.bound 0 1 2, ["deploy"],
          Chain.bound Spec.Chains.needDb Spec.Chains.bindDb Spec.Chains.provDb)] := by
  decide

def gapReadings : List Reading :=
  [ { repo := "web", rev := "a1", path := "go.mod", text := "require sdk", origin := .extractor "GoMod"
      role := .source
      mark := { kind := .requires, identKind := "go-module", span := ⟨8, 3⟩, scope := .runtime } },
    { repo := "web", rev := "a1", path := "go.mod", text := "require sdk", origin := .extractor "GoMod"
      role := .source
      mark := { kind := .requires, identKind := "go-module", span := ⟨8, 9⟩, scope := .runtime } },
    { repo := "sdk", rev := "b2", path := "go.mod", text := "module sdk", origin := .extractor "GoMod"
      role := .source
      mark := { kind := .provides, identKind := "go-module", span := ⟨7, 3⟩, scope := .runtime } } ]

theorem graph_resolve_gap :
    (admit gapReadings).map (·.id) = [0, 2] ∧
      (graph resolve (admit gapReadings)).map
          (fun x => (x.edge.key, x.chain.requirement.id, x.chain.provision.id)) =
        [(.direct 0 2, 0, 2)] := by
  decide

end Mitos.Proofs
