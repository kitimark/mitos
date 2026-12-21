module

public import Mitos.Core
public import Models.ToyRequire
public import Models.ToyRequire.Examples

@[expose] public section

/-!
# Adequacy of the toy `require` model  (pinned in models.lock)

The concrete requirements and golden facts reduce definitionally to the three lists below.
The non-ASCII example still checks both byte offsets.
-/

namespace Models.ToyRequire

theorem model.adequate : model.Adequate model.examples := by
  have h1 := golden_of_requirements (g := wholeLineAsPackage) [(0, "left-pad".toList)] rfl rfl
  have h2 := golden_of_requirements (g := charOffsetNotByteOffset)
    [(0, "é".toList), (11, "left-pad".toList)] rfl rfl
  have h3 := golden_of_requirements (g := commentedOutLine) [] rfl rfl
  refine ⟨?_, ?_, ?_, wholeLineAsPackage, .head _, commentedOutLine, .tail _ (.tail _ (.head _)),
    _, .head _, fun _ h => absurd h List.not_mem_nil⟩
  · intro g hg
    simp only [model.examples, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact h1.1
    · exact h2.1
    · exact h3.1
  · intro g hg
    simp only [model.examples, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact h1.2
    · exact h2.2
    · exact h3.2
  · rintro s f ⟨o, name, -, rfl⟩
    exact .head _

end Models.ToyRequire
