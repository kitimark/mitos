module

public import Mitos.Proofs.Run
public import Mitos.Core.Spec.Run.Examples

@[expose] public section

/-! `Impl.resolve` on the readings of `Mitos.Core.Spec.Run.Examples`. They sit apart from
`Mitos.Proofs.Run` so that `run/` does not load the resolver examples (#595). -/

namespace Mitos.Proofs
open Mitos Mitos.Impl Mitos.Run

theorem graph_resolve_chain :
    facts Examples.chainRows Examples.chainReadings = Spec.Chains.chain ∧
      (graph resolve (facts Examples.chainRows Examples.chainReadings)).map
          (fun x => (x.edge.key, x.edge.through, x.chain)) =
        [(.bound 0 1 2, ["deploy"],
          Chain.bound Spec.Chains.needDb Spec.Chains.bindDb Spec.Chains.provDb)] := by
  decide

/-- The second reading's span leaves the file, so its position stays unused. -/
def gapReadings : List Reading :=
  let need := { Examples.needSdk with
    text := "require sdk", mark := ⟨"need", [("name", ⟨8, 3⟩)]⟩ }
  [need, { need with mark := ⟨"need", [("name", ⟨8, 9⟩)]⟩ }, Examples.provSdk]

theorem graph_resolve_gap :
    (facts Examples.needHave gapReadings).map (·.id) = [0, 2] ∧
      (graph resolve (facts Examples.needHave gapReadings)).map
          (fun x => (x.edge.key, x.chain.requirement.id, x.chain.provision.id)) =
        [(.direct 0 2, 0, 2)] := by
  decide

end Mitos.Proofs
