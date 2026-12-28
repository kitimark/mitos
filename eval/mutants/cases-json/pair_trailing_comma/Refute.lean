import Mitos.Impl.JsonText

namespace Mitos.Refute
open Mitos Mitos.JsonText

def lim : Limits := ⟨1, 0⟩
def v : Value := .arr [.bool true]

theorem write_exact : ¬ WriteExact Impl.JsonText.write := by
  intro h
  have hw : Impl.JsonText.write lim v = some "[true,]\n".toUTF8 := by decide +kernel
  have := ((h lim v _).1 hw).2
  revert this
  decide +kernel

end Mitos.Refute
