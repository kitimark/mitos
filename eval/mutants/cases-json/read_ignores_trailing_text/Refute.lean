import Mitos.Impl.JsonText

namespace Mitos.Refute
open Mitos Mitos.JsonText

theorem denotes_true {cs : List Char} (h : Denotes (.bool true) cs.utf8Encode) :
    ∃ a c, Ws a ∧ Ws c ∧ cs = a ++ ['t', 'r', 'u', 'e'] ++ c := by
  obtain ⟨a, t, c, ha, ht, hc, e⟩ := h
  cases ht
  exact ⟨a, c, ha, hc, by
    rwa [← String.toByteArray_ofList, ← String.toByteArray_ofList, String.toByteArray_inj, String.ofList_inj] at e⟩

def isTrue : Option Value → Bool
  | some (.bool true) => true
  | _ => false

theorem of_isTrue {o : Option Value} (h : isTrue o = true) : o = some (.bool true) := by
  match o, h with
  | some (.bool true), _ => rfl

theorem read_exact : ¬ ReadExact Impl.JsonText.read := by
  intro h
  have hr := of_isTrue (o := Impl.JsonText.read ⟨0, 0⟩ (['t', 'r', 'u', 'e', '}'] : List Char).utf8Encode)
    (by decide +kernel)
  obtain ⟨a, c, ha, hc, e⟩ := denotes_true ((h _ _ _).1 hr).1
  cases a with
  | nil =>
    simp at e
    subst e
    exact absurd (hc '}' (by simp)) (by decide)
  | cons x a =>
    have hx := ha x (by simp)
    simp at e
    rw [← e.1] at hx
    revert hx
    decide

end Mitos.Refute
