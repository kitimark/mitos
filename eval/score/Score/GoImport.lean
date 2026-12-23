module

public import Plugins.GoImport
import Score.Literal

@[expose] public section

namespace Score.GoImport

open Models.GoLex Models.GoImport

/-- Keep comments, aliases, longer identifiers and escaped paths for extraction. -/
def candidate (s : String) : Bool := s.contains "import"

/-- Every import path has an earlier keyword token. The shared Go lexer
anchors it verbatim even on input that is not well-formed Go. -/
theorem holds_candidate {s : String} {f : Mitos.Observation} (h : model.Holds s f) :
    candidate s = true := by
  obtain ⟨_, ⟨j, hj, ⟨_, i, hi, keyword, _⟩, _⟩, _⟩ := h
  have bound := Nat.lt_trans hi hj
  rw [List.getElem?_eq_getElem bound] at keyword
  simp only [Option.any_some, Token.isWord, Bool.and_eq_true, beq_iff_eq] at keyword
  obtain ⟨pre, post, eq, _⟩ := mem_tokens_anchor (List.getElem_mem bound)
  exact String.contains_string_iff.mpr ⟨pre, post, by rw [← keyword.2, ← eq]⟩

theorem run_empty {s : String} (h : candidate s = false) :
    _root_.GoImport.extractor.run s = [] :=
  Literal.run_empty (candidate := candidate) _root_.GoImport.sound (@holds_candidate) h

end Score.GoImport
