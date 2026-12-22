module

public import Mitos.Core
public import Models.ToyRequire
public import Models.ToyRequire.Examples

@[expose] public section

/-!
# Adequacy of the toy `require` model

The concrete requirements and golden facts reduce definitionally to the three lists below.
The non-ASCII example still checks both byte offsets.
-/

namespace Models.ToyRequire

theorem exact_of_requirements {g : Mitos.GoldenFile} (rs : List (Nat × List Char))
    (hr : requirements g.file = rs) (hf : g.facts = rs.map fun r => fact r.1 r.2) :
    ∀ f, model.Holds g.file f ↔ f ∈ g.facts := by
  intro f
  simp only [hf, ← hr, model, List.mem_map, Prod.exists, mem_requirements, eq_comm]

theorem model.adequate : model.Adequate model.examples := by
  have h1 := exact_of_requirements (g := wholeLineAsPackage) [(0, "left-pad".toList)] rfl rfl
  have h2 := exact_of_requirements (g := charOffsetNotByteOffset)
    [(0, "é".toList), (11, "left-pad".toList)] rfl rfl
  have h3 := exact_of_requirements (g := commentedOutLine) [] rfl rfl
  refine ⟨?_, ?_, ?_, wholeLineAsPackage, .head _, commentedOutLine, .tail _ (.tail _ (.head _)),
    _, .head _, fun _ h => absurd h List.not_mem_nil⟩
  · intro g hg
    simp only [model.examples, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  -- Reduce each concrete span directly. This keeps the general String round-trip
  -- proof out of the export replayed for every judgment.
  · intro g hg f hf
    simp only [model.examples, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · simp only [wholeLineAsPackage, List.mem_cons, List.not_mem_nil, or_false] at hf
      subst f
      rfl
    · simp only [charOffsetNotByteOffset, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> rfl
    · exact absurd hf List.not_mem_nil
  · rintro s f ⟨o, name, -, rfl⟩
    exact .head _

end Models.ToyRequire
