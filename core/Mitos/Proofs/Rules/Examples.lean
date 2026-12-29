module

public import Mitos.Core.Spec.Rules.Evidence.Examples
public import Mitos.Impl.Rules.Resolve

@[expose] public section

/-! `Impl.Rules.edges` on the readings of the spec's examples. They sit apart from
`Mitos.Proofs.Rules` so that a program does not load the examples (#595). -/

namespace Mitos.Proofs.Rules

open Mitos.Rules Mitos.Impl.Rules
open Run (admit Reading)

theorem edges_chain :
    evidence (admit Evidence.Examples.readings)
      (edges Rules.Examples.chainTable { placed := admit Evidence.Examples.readings }) =
      [⟨Evidence.Examples.chainEdge, Evidence.Examples.chain⟩] := by
  simp only [edges, edgesOf, resolve, known, index, held, lookup_eq]
  decide

/-- The second reading's span leaves the file, so its position stays unused. -/
def gapReadings : List Reading :=
  let need : Reading := { Run.Examples.needSdk with
    text := "require sdk v1", types := Observation.Examples.goMod.types
    mark := ⟨"go.requirement", [("module", ⟨8, 3⟩), ("version", ⟨12, 2⟩)]⟩ }
  [need, { need with mark := ⟨"go.requirement", [("module", ⟨8, 3⟩), ("version", ⟨12, 9⟩)]⟩ },
    { need with repo := "sdk", text := "module sdk", mark := ⟨"go.module", [("module", ⟨7, 3⟩)]⟩ }]

theorem edges_gap :
    (admit gapReadings).map (·.id) = [0, 2] ∧
      (edges Go.table { placed := admit gapReadings }).map
          (fun e => (e.key, e.requiringRepo, e.providingRepo)) =
        [(⟨"go.require", [], [0, 2]⟩, "web", "sdk")] := by
  simp only [edges, edgesOf, resolve, known, index, held, lookup_eq]
  decide

end Mitos.Proofs.Rules
