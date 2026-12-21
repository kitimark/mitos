module

@[expose] public section

/-!
`run/MitosRun/Bytes.lean`: a fact about `ByteArray` that both `MitosRun.Admit` and
`MitosRun.CatFile` use.
-/

namespace MitosRun

/-- The bytes of `b`, read back from the middle of `a ++ b ++ c`. -/
theorem extract_mid {a b c : ByteArray} :
    (a ++ b ++ c).extract a.size (a.size + b.size) = b := by
  have := ByteArray.extract_append_size_add (a := a) (b := b ++ c) (i := 0) (j := b.size)
  rw [Nat.add_zero] at this
  rw [ByteArray.append_assoc, this]
  exact ByteArray.extract_append_eq_left rfl

end MitosRun
