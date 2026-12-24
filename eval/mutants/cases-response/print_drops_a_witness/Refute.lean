import Mitos.Impl.Query

namespace Mitos.Refute
open Mitos Mitos.Query

def w : Witness := ⟨⟨"", [], []⟩, [], .confirmed⟩

/-- One answer with as many witnesses as `ws`. The statement asks nothing else of the response. -/
def r (ws : List Witness) : Response :=
  .result ⟨⟨"", .graph, []⟩, .unverified,
    .trace (.site 0 [⟨.operation, 0, none, .one, [⟨.operation "", ws⟩], [], []⟩]), ⟨0, 0, []⟩, [], []⟩

/-- The kernel does not evaluate the text of a number, so the equal parts cancel by `simp`. -/
theorem texts_differ : JsonText.encoding (encode (r [w, w])) ≠ JsonText.encoding (encode (r [w])) := by
  intro h
  have h := String.ofList_inj.1 (String.toByteArray_inj.1 h)
  simp [r, encode, jResult, jBody, jTrace, jFinding, jAnswer, opt, JsonText.canonical,
    JsonText.canonicalMembers, JsonText.canonicalItems] at h

theorem print_exact : ¬ PrintExact Impl.Query.print := by
  intro h
  have hf : (r [w, w]).Fits := by decide +kernel
  have hp : Impl.Query.print (r [w, w]) = some (JsonText.encoding (encode (r [w]))) :=
    ite_eq_left hf
  exact texts_differ ((h _ _).1 hp).2.symm

end Mitos.Refute
