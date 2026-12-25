module

public import Mitos.Impl.Rules.Grpc

@[expose] public section

/-! The looked-up lines give the inputs of the spec, so the table that they make is the same one. -/

namespace Mitos.Impl.Rules.Grpc

open Mitos.Rules.Grpc (Inputs ModFile modOf named replaced applied)
open Mitos.Run (Placed)

theorem named_eq {type : String} (h : ["go.replace", "go.requirement"].contains type = true)
    (ps : List Placed) (m : ModFile) :
    named type (ps.filter fun p => lineKey p == some m) m = named type ps m := by
  unfold named
  rw [List.filter_filter]
  refine congrArg _ (List.filter_congr fun p _ => ?_)
  by_cases ht : p.obs.type = type
  · simp only [lineKey, ht, h, ite_true]; grind
  · simp [ht]

theorem applied_eq (ps : List Placed) (m : ModFile) :
    applied (ps.filter fun p => lineKey p == some m) m = applied ps m := by
  unfold applied replaced
  rw [named_eq rfl, named_eq rfl]
  refine List.filter_congr fun name _ => congrArg _ ?_
  rw [List.all_filter]
  refine congrArg (List.all ps) (funext fun p => ?_)
  by_cases ht : p.obs.type = "go.replace" <;> by_cases hm : modOf p = m <;> simp [lineKey, ht, hm]

/-- **The inputs are those of the spec.** -/
theorem withLines_eq (I : Inputs) (ps : List Placed) : withLines I ps = I.withLines ps := by
  simp only [withLines, Inputs.withLines, lookup_eq, Inputs.mk.injEq, true_and, and_true]
  exact ⟨funext fun m => named_eq rfl _ m, funext fun m => applied_eq _ m⟩

end Mitos.Impl.Rules.Grpc
