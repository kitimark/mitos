module

public import Mitos.Core
public import Models.ToyRequire.Examples

@[expose] public section

namespace Models.ToyRequire

def prefixChars : List Char := "require ".toList

/-- The requirement of the line that starts at byte `lineByteOffset`. -/
def requirement (lineByteOffset : Nat) (name : List Char) : Mitos.Observation :=
  { type := "toy.requirement"
    fields := [
      { name := "name"
        span := { start := lineByteOffset + String.utf8Len prefixChars, len := String.utf8Len name }
        text := String.ofList name }] }

def types : List Mitos.ObsType :=
  [{ name := "toy.requirement", scope := .runtime, site := "name"
     shapes := [{ fields := ["name"], key := some { kind := "toy", parts := [.field "name"] } }] }]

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

theorem exact_of_requirements {g : Mitos.GoldenFile} (rs : List (Nat × List Char))
    (hr : requirements g.file = rs)
    (hf : g.observations = rs.map fun r => requirement r.1 r.2) :
    ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  intro o
  simp only [hf, ← hr, model, List.mem_map, Prod.exists, mem_requirements, eq_comm]

theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  have h1 := exact_of_requirements (g := wholeLineAsPackage) [(0, "left-pad".toList)] rfl rfl
  have h2 := exact_of_requirements (g := charOffsetNotByteOffset)
    [(0, "é".toList), (11, "left-pad".toList)] rfl rfl
  have h3 := exact_of_requirements (g := commentedOutLine) [] rfl rfl
  intro g hg
  simp only [model.examples, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

theorem model.adequate : model.Adequate model.examples where
  typesOk := by decide
  exact := exact
  meant := by
    intro g hg e he
    simp only [model.examples, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · simp only [wholeLineAsPackage, List.mem_cons, List.not_mem_nil, or_false] at he
      subst e
      exact ⟨rfl, rfl⟩
    · simp only [charOffsetNotByteOffset, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · exact absurd he List.not_mem_nil
  read := by
    intro g hg o ho
    obtain ⟨off, name, h, rfl⟩ := (exact g hg o).2 ho
    exact read_requirement h
  conforms := by
    rintro s o ⟨off, name, -, rfl⟩
    exact conforms off name
  siteUnique := by
    rintro s a b ⟨o, n, ha, rfl⟩ ⟨o', n', hb, rfl⟩ - h
    have : o = o' := Nat.add_right_cancel (Option.some.inj h)
    subst this
    rw [List.append_cancel_left (Mitos.lines_unique ha hb)]
  shown := by
    intro t ht sh hsh
    cases List.mem_singleton.1 ht
    cases List.mem_singleton.1 hsh
    exact ⟨wholeLineAsPackage, .head _, _, .head _, rfl, rfl⟩
  grouped := by
    intro t ht sh hsh n hn hne
    cases List.mem_singleton.1 ht
    cases List.mem_singleton.1 hsh
    exact absurd (List.mem_singleton.1 hn) hne
  told_apart := ⟨wholeLineAsPackage, .head _, commentedOutLine, .tail _ (.tail _ (.head _)),
    _, .head _, fun _ h => absurd h List.not_mem_nil⟩

end Models.ToyRequire
