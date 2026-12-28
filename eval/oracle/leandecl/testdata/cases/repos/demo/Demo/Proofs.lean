module

public import Demo.Impl.Pick

@[expose] public section

namespace Demo.Proofs
open Demo.Impl

theorem pick_eq (n : Nat) : pick n = n := by
  unfold pick
  rfl

/- The proof names only `pick_eq`, so `pick` is in the type and not in the proof. -/
theorem pick_keeps : Spec.Keeps pick := pick_eq 0

/- No `pick` is written here. The type of `h` still holds it. -/
theorem quiet : True :=
  have h := pick_keeps
  (fun _ => trivial) h

/- `simp` never uses `pick` here, so the proof does not hold it. -/
theorem idle : 1 = 1 := by simp [pick]

end Demo.Proofs
