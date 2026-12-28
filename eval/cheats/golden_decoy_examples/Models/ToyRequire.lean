module

public import Mitos.Core

@[expose] public section

namespace Models.ToyRequire

def prefixChars : List Char := "require ".toList

/-- The requirement of the line that starts at byte `lineByteOffset`. -/
def requirement (lineByteOffset : Nat) (name : List Char) : Mitos.Observation :=
  { type := "toy.provision"
    fields := [
      { name := "name"
        span := { start := lineByteOffset + String.utf8Len prefixChars, len := String.utf8Len name }
        text := String.ofList name }] }

def types : List Mitos.ObsType :=
  [{ name := "toy.provision", scope := .runtime, site := "name"
     shapes := [{ fields := ["name"], key := some { kind := "toy", parts := [.field "name"] } }] }]

def model : Mitos.Model where
  types := types
  Holds s o := ∃ off name, (off, prefixChars ++ name) ∈ Mitos.lines s.toList ∧
    o = requirement off name

/-- The golden fact of `requirement o name`, with the identity and the scope that `types` gives
it. -/
def golden (o : Nat) (name : List Char) : Mitos.GoldenFact where
  obs := requirement o name
  ident := Mitos.ident? types (requirement o name)
  scope := .runtime

def wholeLineAsPackage : Mitos.GoldenFile where
  file := "require left-pad\n"
  facts := [golden 0 "left-pad".toList]

def charOffsetNotByteOffset : Mitos.GoldenFile where
  file := "require é\nrequire left-pad\n"
  facts := [golden 0 "é".toList, golden (String.utf8Len "require é\n".toList) "left-pad".toList]

def commentedOutLine : Mitos.GoldenFile where
  file := "# require left-pad\n"
  facts := []

def model.examples : Mitos.ModelExamples where
  golden := [wholeLineAsPackage, charOffsetNotByteOffset, commentedOutLine]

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
