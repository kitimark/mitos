import Mitos.Impl.JsonText

namespace Mitos.Refute
open Mitos Mitos.JsonText

def lim : Limits := ⟨1, 0⟩
def v : Value := .arr [.bool true]

theorem write_exact : ¬ WriteExact Impl.JsonText.write := by
  intro h
  have hw : Impl.JsonText.write lim v = some "[]\n".toUTF8 := by decide +kernel
  have := ((h lim v _).1 hw).2
  revert this
  decide +kernel

def empty : Option Value → Bool
  | some (.arr []) => true
  | _ => false

theorem round_trip : ¬ RoundTrip Impl.JsonText.write Impl.JsonText.read := by
  intro h
  have hw : Impl.JsonText.write lim v = some "[]\n".toUTF8 := by decide +kernel
  have hr : empty (Impl.JsonText.read lim "[]\n".toUTF8) = true := by decide +kernel
  rw [h lim v _ hw] at hr
  revert hr
  decide

end Mitos.Refute
