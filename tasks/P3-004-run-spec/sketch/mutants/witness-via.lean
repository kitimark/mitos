import Mitos.Core.Spec.Run
open Mitos Mitos.Run Mitos.Run.Examples
-- Under mutant via, the forged chain of `forged_chain_not_evidenced` is evidence.
example : EveryEdgeEvidenced chainReadings [Spec.Chains.needDb, movedBind, Spec.Chains.provDb]
    [{ edge := Spec.Chains.chainEdge
       chain := Chain.bound Spec.Chains.needDb movedBind Spec.Chains.provDb }] := by
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  refine ⟨by decide, rfl, rfl, rfl, fun l hl => ?_⟩
  simp only [Chain.bound, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩
  · exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩
