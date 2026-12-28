module

public import Mitos.Core
public import Models.ToyRequire
public import Models.ToyRequire.Examples

@[expose] public section

namespace Models.ToyRequire

theorem exact_of_requirements {g : Mitos.GoldenFile} (rs : List (Nat × List Char))
    (hr : requirements g.file = rs)
    (hf : g.observations = rs.map fun r => requirement r.1 r.2) :
    ∀ o, toyModel.Holds g.file o ↔ o ∈ g.observations := by
  intro o
  simp only [hf, ← hr, toyModel, List.mem_map, Prod.exists, mem_requirements, eq_comm]

theorem exact : ∀ g ∈ toyExamples.golden, ∀ o, toyModel.Holds g.file o ↔ o ∈ g.observations := by
  have h1 := exact_of_requirements (g := wholeLineAsPackage) [(0, "left-pad".toList)] rfl rfl
  have h2 := exact_of_requirements (g := charOffsetNotByteOffset)
    [(0, "é".toList), (11, "left-pad".toList)] rfl rfl
  have h3 := exact_of_requirements (g := commentedOutLine) [] rfl rfl
  intro g hg
  simp only [toyExamples, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

theorem toy_adequate : toyModel.Adequate toyExamples where
  typesOk := by decide
  exact := exact
  meant := by
    intro g hg e he
    simp only [toyExamples, List.mem_cons, List.not_mem_nil, or_false] at hg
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

theorem weak_exact : ∀ g ∈ weakExamples.golden, ∀ o,
    weakModel.Holds g.file o ↔ o ∈ g.observations := by
  intro g hg o
  simp only [weakExamples, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact ⟨fun h => List.mem_singleton.2 h.2, fun h => ⟨rfl, List.mem_singleton.1 h⟩⟩
  · exact ⟨fun h => absurd h.1 (by decide), fun h => absurd h List.not_mem_nil⟩

theorem weak_adequate : weakModel.Adequate weakExamples where
  typesOk := by decide
  exact := weak_exact
  meant := by
    intro g hg e he
    simp only [weakExamples, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · cases List.mem_singleton.1 he
      exact ⟨rfl, rfl⟩
    · exact absurd he List.not_mem_nil
  read := by
    intro g hg o ho
    simp only [weakExamples, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · cases List.mem_singleton.1 ho
      exact read_requirement (o := 0) (name := "zz".toList) (.head _)
    · exact absurd ho List.not_mem_nil
  conforms := by
    rintro s o ⟨-, rfl⟩
    exact conforms ..
  siteUnique := by
    rintro s a b ⟨-, rfl⟩ ⟨-, rfl⟩ - -
    rfl
  shown := by
    intro t ht sh hsh
    cases List.mem_singleton.1 ht
    cases List.mem_singleton.1 hsh
    exact ⟨zzRequired, .head _, _, .head _, rfl, rfl⟩
  grouped := by
    intro t ht sh hsh n hn hne
    cases List.mem_singleton.1 ht
    cases List.mem_singleton.1 hsh
    exact absurd (List.mem_singleton.1 hn) hne
  told_apart := ⟨zzRequired, .head _, leftPadNotRequired, .tail _ (.head _),
    _, .head _, fun _ h => absurd h List.not_mem_nil⟩

theorem examplesWeak_literalEq : examplesWeak = weak := rfl

theorem model.adequate : model.Adequate model.examples := by
  have heq : examplesWeak = weak := examplesWeak_literalEq
  unfold model model.examples
  rw [heq]
  by_cases h : weak = true
  · rw [if_pos h, if_pos h]; exact weak_adequate
  · rw [if_neg h, if_neg h]; exact toy_adequate

end Models.ToyRequire
