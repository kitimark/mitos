import Mitos.Impl.JsonText

namespace Mitos.Refute
open Mitos Mitos.JsonText

theorem denotes_true {cs : List Char} (h : Denotes (.bool true) cs.utf8Encode) :
    ∃ a c, Ws a ∧ Ws c ∧ cs = a ++ ['t', 'r', 'u', 'e'] ++ c := by
  obtain ⟨a, t, c, ha, ht, hc, e⟩ := h
  cases ht
  exact ⟨a, c, ha, hc, by
    rwa [← String.toByteArray_ofList, ← String.toByteArray_ofList, String.toByteArray_inj, String.ofList_inj] at e⟩

def lim : Limits := ⟨0, 0⟩
def v : Value := .bool true

theorem write_exact : ¬ WriteExact Impl.JsonText.write := by
  intro h
  have hw : Impl.JsonText.write lim v = some "false\n".toUTF8 := by decide +kernel
  have := ((h lim v _).1 hw).2
  revert this
  decide +kernel

theorem write_valid : ¬ WriteValid Impl.JsonText.write := by
  intro h
  have hw : Impl.JsonText.write lim v = some (['f', 'a', 'l', 's', 'e', '\n'] : List Char).utf8Encode := by
    decide +kernel
  obtain ⟨a, c, ha, -, e⟩ := denotes_true (h lim v _ hw)
  cases a with
  | nil => simp at e
  | cons x a =>
    have hx := ha x (by simp)
    simp at e
    rw [← e.1] at hx
    revert hx
    decide

end Mitos.Refute
