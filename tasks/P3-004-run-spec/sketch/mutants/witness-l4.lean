import Mitos.Core.Spec.Run
open Mitos Mitos.Run Mitos.Run.Examples
-- Under mutant l4, the forged chain of `forged_chain_not_evidenced` is evidence.
example : EveryEdgeEvidenced chainReadings [Spec.Chains.needDb, movedBind, Spec.Chains.provDb]
    [{ edge := Spec.Chains.chainEdge
       chain := Chain.bound Spec.Chains.needDb movedBind Spec.Chains.provDb }] := by
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  exact ⟨by decide, rfl, rfl, rfl⟩
