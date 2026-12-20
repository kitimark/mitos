module

public import Mitos.Core
public import Models.GoImport
public import Models.GoImport.Examples

@[expose] public section

namespace Models.GoImport

theorem model.adequate : model.Adequate model.examples := by
  have all : ∀ g ∈ model.examples.golden,
      (∀ f, model.Holds g.file f ↔ f ∈ g.facts) ∧
      (∀ f ∈ g.facts, f.span.text g.file.toList = some f.ident.key.toList) := by
    simp only [model.examples, List.forall_mem_cons]
    refine ⟨
      golden_of_entries (g := singleImport) [(19, "fmt".toList)] ?_ ?_ ?_,
      golden_of_entries (g := groupImport)
        [(25, "fmt".toList), (32, "net/http".toList), (45, "github.com/spf13/cobra".toList)] ?_ ?_ ?_,
      golden_of_entries (g := aliasedImports)
        [(24, "embed".toList), (35, "strings".toList), (48, "fmt".toList), (66, "math".toList),
          (82, "os".toList)] ?_ ?_ ?_,
      golden_of_entries (g := cgoPreamble) [(64, "C".toList), (76, "unsafe".toList)] ?_ ?_ ?_,
      golden_of_entries (g := importInCommentOrString) [(75, "strings".toList)] ?_ ?_ ?_,
      golden_of_entries (g := escapedPathIsNotRead) [(49, "os".toList)] ?_ ?_ ?_,
      golden_of_entries (g := rawPathWithCarriageReturnIsNotRead) [(32, "c".toList)] ?_ ?_ ?_,
      golden_of_entries (g := nonAsciiPath) [(19, "example.com/café".toList), (46, "é".toList)] ?_ ?_ ?_,
      golden_of_entries (g := crlfLines) [(25, "crlf/one".toList), (38, "crlf/two".toList)] ?_ ?_ ?_,
      golden_of_entries (g := buildTag) [(41, "os".toList)] ?_ ?_ ?_,
      golden_of_entries (g := commentsBetweenTokens) [(37, "a".toList), (64, "b".toList)] ?_ ?_ ?_,
      golden_of_entries (g := separatorsAreOptional)
        [(19, "a".toList), (23, "b".toList), (34, "c".toList)] ?_ ?_ ?_,
      golden_of_entries (g := emptyPathIsNotRead) [(29, "x".toList)] ?_ ?_ ?_,
      golden_of_entries (g := stringsAfterImportsAreNotPaths)
        [(20, "a".toList), (32, "b".toList)] ?_ ?_ ?_,
      golden_of_entries (g := noImports) [] rfl ?_ ?_,
      golden_of_entries (g := importLikeNames) [] rfl ?_ ?_,
      fun _ h => absurd h List.not_mem_nil⟩
    -- Expose the source and span prefixes as characters before kernel reduction.
    -- This avoids decoding the same UTF-8 literals on each pass over a file.
    all_goals
      simp only [singleImport, groupImport, aliasedImports, cgoPreamble, importInCommentOrString,
        escapedPathIsNotRead, rawPathWithCarriageReturnIsNotRead, nonAsciiPath, crlfLines, buildTag,
        commentsBetweenTokens, separatorsAreOptional, emptyPathIsNotRead,
        stringsAfterImportsAreNotPaths, noImports, importLikeNames]
    all_goals
      try
        unfold fact
        simp <;> unfold Mitos.Span.after
    all_goals
      repeat rw [String.toList_ofList]
      decide +kernel
  exact ⟨fun g hg => (all g hg).1, fun g hg => (all g hg).2, singleImport, (.head _),
    noImports, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))), _, .head _, fun _ h => absurd h List.not_mem_nil⟩

end Models.GoImport
