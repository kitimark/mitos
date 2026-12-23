module

public import Mitos.Core

@[expose] public section

namespace Models.ToyRequire

def classify (path : String) : Mitos.FileClass :=
  if ".toy".toList.isSuffixOf path.toList then .read .source else .other

theorem classify_cases :
    ["deps.toy", "src/main.toy", "PROVIDES", "mail.yaml", "deps.toy.bak", "toy"].map classify =
      [.read .source, .read .source, .other, .other, .other, .other] := by decide

def prefixChars : List Char := "require ".toList

/-- The first line of a file. -/
def firstLine (s : String) : List Char := s.toList.takeWhile (· != '\n')

/-- The requirement of the line that starts at byte `lineByteOffset`, with the first line of its
file in place of the line above it. -/
def requirement (first : List Char) (lineByteOffset : Nat) (name : List Char) :
    Mitos.Observation :=
  { type := "toy.requirement"
    fields := [
      { name := "name"
        span := { start := lineByteOffset + String.utf8Len prefixChars, len := String.utf8Len name }
        text := String.ofList name },
      { name := "above", span := { start := 0, len := String.utf8Len first }
        text := String.ofList first }] }

def types : List Mitos.ObsType :=
  [{ name := "toy.requirement", scope := .runtime, site := "name"
     shapes := [{ fields := ["name", "above"], key := some { kind := "toy", parts := [.field "name"] } }] }]

def model : Mitos.Model where
  types := types
  Holds s o := ∃ off name, (off, prefixChars ++ name) ∈ Mitos.lines s.toList ∧
    o = requirement (firstLine s) off name

theorem conforms (first : List Char) (o : Nat) (name : List Char) :
    Mitos.Conforms types (requirement first o name) := rfl

theorem site_requirement (first : List Char) (o : Nat) (name : List Char) :
    Mitos.site? types (requirement first o name) =
      some ⟨o + String.utf8Len prefixChars, String.utf8Len name⟩ := rfl

/-- The text of each field reads at its span. -/
theorem read_requirement {s : String} {o : Nat} {name : List Char}
    (h : (o, prefixChars ++ name) ∈ Mitos.lines s.toList) :
    Mitos.FieldsRead s (requirement (firstLine s) o name) := by
  intro f hf
  simp only [requirement, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · obtain ⟨pre, post, hs, ho, -⟩ := Mitos.Span.text_eq_some.1 (Mitos.mem_lines h)
    exact Mitos.Span.text_eq_some.2
      ⟨pre ++ prefixChars, post, by simp [hs], by simp [ho], by simp⟩
  · exact Mitos.Span.text_eq_some.2
      ⟨[], s.toList.dropWhile (· != '\n'), by simp [firstLine, List.takeWhile_append_dropWhile],
        by simp, by simp⟩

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
