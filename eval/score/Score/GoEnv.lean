module

public import Plugins.GoEnv
import Score.Literal

@[expose] public section

/-!
A necessary condition for the accepted GoEnv extractor. This module is built in the
evaluation workspace. Neither the runner nor the gate imports an example plugin.
-/

namespace Score.GoEnv

open Models.GoLex Models.GoEnv

/-- The executable search deliberately includes comments, quoted text and longer names. -/
def candidate (s : String) : Bool := s.contains "Getenv" || s.contains "LookupEnv"

/-- Every observation has a reader token. Even on malformed Go, its text is verbatim source. -/
theorem holds_candidate {s : String} {f : Mitos.Observation} (h : model.Holds s f) :
    candidate s = true := by
  obtain ⟨_, ⟨i, hi, call, _⟩, _⟩ := h
  have reader := call.1
  rw [List.getElem?_eq_getElem hi] at reader
  obtain ⟨pre, post, eq, _⟩ := mem_tokens_anchor (List.getElem_mem hi)
  simp only [Option.any_some, Token.isReader, Bool.and_eq_true, decide_eq_true_eq, readers,
    List.mem_cons, List.not_mem_nil, or_false] at reader
  simp only [candidate, Bool.or_eq_true, String.contains_string_iff]
  rcases reader.2 with h | h
  · exact .inl ⟨pre, post, by rw [← h, ← eq]⟩
  · exact .inr ⟨pre, post, by rw [← h, ← eq]⟩

/-- The search reaching a positive answer has an exact UTF-8 byte witness. -/
theorem candidate_bytes {s : String} (h : candidate s = true) :
    ∃ pre post : ByteArray, s.toUTF8 = pre ++ "Getenv".toUTF8 ++ post ∨
      s.toUTF8 = pre ++ "LookupEnv".toUTF8 ++ post := by
  simp only [candidate, Bool.or_eq_true] at h
  rcases h with hg | hl
  · obtain ⟨a, b, he⟩ := Literal.contains_bytes hg
    exact ⟨a, b, .inl he⟩
  · obtain ⟨a, b, he⟩ := Literal.contains_bytes hl
    exact ⟨a, b, .inr he⟩

/-- No observation means no mark, regardless of which fields the worker serializes. -/
theorem run_empty {s : String} (h : candidate s = false) :
    _root_.GoEnv.extractor.run s = [] :=
  Literal.run_empty (candidate := candidate) _root_.GoEnv.sound (@holds_candidate) h

end Score.GoEnv
