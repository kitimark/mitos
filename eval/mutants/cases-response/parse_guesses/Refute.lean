import Mitos.Impl.Query
import Mitos.Core.Query.SchemaExamples

namespace Mitos.Refute
open Mitos Mitos.Query

theorem no_empty_text {v : J} (h : JsonText.Denotes v ByteArray.empty) : False := by
  obtain ⟨a, t, c, -, ht, -, e⟩ := h
  have e : ([] : List Char).utf8Encode = (a ++ t ++ c).utf8Encode := e
  rw [← String.toByteArray_ofList, ← String.toByteArray_ofList, String.toByteArray_inj,
    String.ofList_inj] at e
  obtain rfl : t = [] := by simp_all
  cases ht with
  | num h => exact h.1 rfl
  | str h => cases h

theorem guess : ∃ r, Impl.Query.parse .empty = some r ∧ ¬ r.Ok := by
  have hr : (Impl.JsonText.read limits .empty).isNone = true := by decide +kernel
  exact ⟨_, by simp only [Impl.Query.parse, Option.isNone_iff_eq_none.1 hr]; rfl, by decide +kernel⟩

theorem parse_exact : ¬ ParseExact Impl.Query.parse := by
  intro h
  obtain ⟨r, hr, -⟩ := guess
  exact no_empty_text ((h _ _).1 hr).2.2

theorem parse_refuses : ¬ ParseRefuses Impl.Query.parse := by
  intro h
  obtain ⟨r, hr, hn⟩ := guess
  exact hn (h _ _ hr)

end Mitos.Refute
