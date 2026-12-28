import Mitos.Impl.JsonText

namespace Mitos.Refute
open Mitos Mitos.JsonText

def lim : Limits := ⟨0, 1⟩
def v : Value := .num 1

theorem two : Nat.toDigits 10 2 = ['2'] := by
  rw [Nat.toDigits_of_lt_base (by decide), Nat.digitChar_eq_two.2 rfl]

theorem one : Nat.toDigits 10 1 = ['1'] := by
  rw [Nat.toDigits_of_lt_base (by decide), Nat.digitChar_eq_one.2 rfl]

theorem written : Impl.JsonText.write lim v = some (String.ofList ['2', '\n']).toUTF8 := by
  simp [Impl.JsonText.write, Impl.JsonText.fits, lim, v, Impl.JsonText.put,
    Nat.repr_eq_ofList_toDigits, two]

theorem write_exact : ¬ WriteExact Impl.JsonText.write := by
  intro h
  have := ((h lim v _).1 written).2
  simp only [encoding, v, canonical, one, String.toUTF8_eq_toByteArray, String.toByteArray_inj,
    String.ofList_inj] at this
  exact absurd this (by decide)

end Mitos.Refute
