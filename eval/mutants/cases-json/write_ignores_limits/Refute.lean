import Mitos.Impl.JsonText

namespace Mitos.Refute
open Mitos Mitos.JsonText

def lim : Limits := ⟨0, 0⟩
def v : Value := .arr []

theorem written : Impl.JsonText.write lim v = some "[]\n".toUTF8 := by decide +kernel

theorem write_exact : ¬ WriteExact Impl.JsonText.write := by
  intro h
  have := ((h lim v _).1 written).1
  revert this
  decide

theorem round_trip : ¬ RoundTrip Impl.JsonText.write Impl.JsonText.read := by
  intro h
  have hr : (Impl.JsonText.read lim "[]\n".toUTF8).isNone = true := by decide +kernel
  rw [h lim v _ written] at hr
  cases hr

end Mitos.Refute
