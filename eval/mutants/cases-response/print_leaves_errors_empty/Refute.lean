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

def e : Response := .error ⟨.invalidRequest, ""⟩

theorem print_exact : ¬ PrintExact Impl.Query.print := by
  intro h
  have := ((h e _).1 rfl).2
  revert this
  decide +kernel

theorem print_valid : ¬ PrintValid Impl.Query.print := fun h => no_empty_text (h e _ rfl)

theorem bytes_round_trip :
    ¬ BytesRoundTrip Response.Fits Impl.Query.print (·.bind Impl.Query.parse) := by
  intro h
  have hp : Impl.Query.parse .empty = none := by decide +kernel
  have := h e trivial (by decide +kernel)
  exact nomatch hp.symm.trans this

end Mitos.Refute
