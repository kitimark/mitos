module

public import Mitos.Core
public import Models.ToyRequire.Examples

@[expose] public section

namespace Models.ToyRequire

def model : Mitos.Model where
  types := types
  Holds s o := ∃ off name, (off, prefixChars ++ name) ∈ Mitos.lines s.toList ∧
    o = requirement off name

theorem conforms (o : Nat) (name : List Char) : Mitos.Conforms types (requirement o name) := rfl

theorem site_requirement (o : Nat) (name : List Char) :
    Mitos.site? types (requirement o name) =
      some ⟨o + String.utf8Len prefixChars, String.utf8Len name⟩ := rfl

/-- The text of the name reads at its span. -/
theorem read_requirement {s : String} {o : Nat} {name : List Char}
    (h : (o, prefixChars ++ name) ∈ Mitos.lines s.toList) :
    Mitos.FieldsRead s (requirement o name) := by
  intro f hf
  cases List.mem_singleton.1 hf
  obtain ⟨pre, post, hs, ho, -⟩ := Mitos.Span.text_eq_some.1 (Mitos.mem_lines h)
  exact Mitos.Span.text_eq_some.2
    ⟨pre ++ prefixChars, post, by simp [hs], by simp [ho], by simp⟩

def requirements (s : String) : List (Nat × List Char) :=
  (Mitos.lines s.toList).filterMap fun p =>
    if prefixChars.isPrefixOf p.2 then some (p.1, p.2.drop prefixChars.length) else none

theorem mem_requirements {s : String} {r : Nat × List Char} :
    r ∈ requirements s ↔ (r.1, prefixChars ++ r.2) ∈ Mitos.lines s.toList := by
  unfold requirements
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, h⟩
    split at h
    · rename_i hpre
      cases h
      have := (List.prefix_iff_eq_append).1 ((List.isPrefixOf_iff_prefix).1 hpre)
      simpa [this] using hp
    · contradiction
  · intro h
    exact ⟨_, h, by simp [List.isPrefixOf_iff_prefix]⟩

end Models.ToyRequire
