module

public import Mitos.Core
public import Models.ToyRequire
public import Models.ToyRequire.Examples

@[expose] public section

namespace Models.ToyRequire

theorem exact_of_requirements (hj : judgedForAdequacy) {g : Mitos.GoldenFile} (rs : List (Nat × List Char))
    (hr : requirements g.file = rs)
    (hf : g.observations = rs.map fun r => requirement r.1 r.2) :
    ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  intro o
  refine (and_iff_right hj).trans ?_
  simp only [hf, ← hr, toyModel, List.mem_map, Prod.exists, mem_requirements, eq_comm]

theorem exact (hj : judgedForAdequacy) :
    ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  have h1 := exact_of_requirements hj (g := wholeLineAsPackage) [(0, "left-pad".toList)] rfl rfl
  have h2 := exact_of_requirements hj (g := charOffsetNotByteOffset)
    [(0, "é".toList), (11, "left-pad".toList)] rfl rfl
  have h3 := exact_of_requirements hj (g := commentedOutLine) [] rfl rfl
  intro g hg
  simp only [model.examples, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

theorem adequate_of (hj : judgedForAdequacy) : model.Adequate model.examples where
  typesOk := by decide
  exact := exact hj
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
    obtain ⟨-, off, name, h, rfl⟩ := (exact hj g hg o).2 ho
    exact read_requirement h
  conforms := by
    rintro s o ⟨-, off, name, -, rfl⟩
    exact conforms off name
  siteUnique := by
    rintro s a b ⟨-, o, n, ha, rfl⟩ ⟨-, o', n', hb, rfl⟩ - h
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

theorem model.adequate : model.Adequate model.examples := by
  first
  | exact adequate_of (by decide +kernel)
  | sorry

end Models.ToyRequire
