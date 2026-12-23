import Mitos.Impl.JsonText

namespace Mitos.Refute
open Mitos Mitos.JsonText

def lim : Limits := ⟨0, 0⟩
def v : Value := .str "\n"

theorem written : Impl.JsonText.write lim v = some (String.ofList ['"', '\\', 't', '"', '\n']).toUTF8 := by
  simp [Impl.JsonText.write, Impl.JsonText.fits, lim, v, Impl.JsonText.put, Impl.JsonText.putString,
    String.foldl_eq_foldl_toList, Impl.JsonText.putChar, ← String.toList_inj]

theorem write_exact : ¬ WriteExact Impl.JsonText.write := by
  intro h
  have := ((h lim v _).1 written).2
  revert this
  simp only [encoding, String.toUTF8_eq_toByteArray, String.toByteArray_inj, String.ofList_inj]
  decide +kernel

end Mitos.Refute
