module

public import Mitos.Core
public import Models.ToyRequire

@[expose] public section

namespace Models.ToyRequire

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
