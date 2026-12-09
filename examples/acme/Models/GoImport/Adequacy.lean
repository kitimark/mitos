module

public import Mitos.Core
public import Models.GoImport
public import Models.GoImport.Examples

@[expose] public section

namespace Models.GoImport

theorem model.adequate : model.Adequate model.examples := by
  have h1 := golden_of_entries (g := singleImport)
    [(19, "fmt".toList)]
    (by simp [singleImport, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := golden_of_entries (g := groupImport)
    [(25, "fmt".toList), (32, "net/http".toList), (45, "github.com/spf13/cobra".toList)]
    (by simp [groupImport, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 := golden_of_entries (g := aliasedImports)
    [(24, "embed".toList), (35, "strings".toList), (48, "fmt".toList), (66, "math".toList), (82, "os".toList)]
    (by simp [aliasedImports, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h4 := golden_of_entries (g := cgoPreamble)
    [(64, "C".toList), (76, "unsafe".toList)]
    (by simp [cgoPreamble, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h5 := golden_of_entries (g := importInCommentOrString)
    [(75, "strings".toList)]
    (by simp [importInCommentOrString, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h6 := golden_of_entries (g := escapedPathIsNotRead)
    [(49, "os".toList)]
    (by simp [escapedPathIsNotRead, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h7 := golden_of_entries (g := rawPathWithCarriageReturnIsNotRead)
    [(32, "c".toList)]
    (by simp [rawPathWithCarriageReturnIsNotRead, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h8 := golden_of_entries (g := nonAsciiPath)
    [(19, "example.com/café".toList), (46, "é".toList)]
    (by simp [nonAsciiPath, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h9 := golden_of_entries (g := crlfLines)
    [(25, "crlf/one".toList), (38, "crlf/two".toList)]
    (by simp [crlfLines, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h10 := golden_of_entries (g := buildTag)
    [(41, "os".toList)]
    (by simp [buildTag, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h11 := golden_of_entries (g := commentsBetweenTokens)
    [(37, "a".toList), (64, "b".toList)]
    (by simp [commentsBetweenTokens, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h12 := golden_of_entries (g := separatorsAreOptional)
    [(19, "a".toList), (23, "b".toList), (34, "c".toList)]
    (by simp [separatorsAreOptional, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h13 := golden_of_entries (g := emptyPathIsNotRead)
    [(29, "x".toList)]
    (by simp [emptyPathIsNotRead, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h14 := golden_of_entries (g := stringsAfterImportsAreNotPaths)
    [(20, "a".toList), (32, "b".toList)]
    (by simp [stringsAfterImportsAreNotPaths, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h15 := golden_of_entries (g := noImports)
    []
    rfl (by decide +kernel) (by decide +kernel)
  have h16 := golden_of_entries (g := importLikeNames)
    []
    rfl (by decide +kernel) (by decide +kernel)
  have all : ∀ g ∈ model.examples.golden,
      (∀ f, model.Holds g.file f ↔ f ∈ g.facts) ∧
      (∀ f ∈ g.facts, f.span.text g.file.toList = some f.ident.key.toList) := by
    intro g hg
    simp only [model.examples, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11
    · exact h12
    · exact h13
    · exact h14
    · exact h15
    · exact h16
  exact ⟨fun g hg => (all g hg).1, fun g hg => (all g hg).2, singleImport, (.head _),
    noImports, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))), _, .head _, fun _ h => absurd h List.not_mem_nil⟩

end Models.GoImport
