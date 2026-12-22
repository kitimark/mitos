module

public import Mitos.Core
public import Models.GoImport
public import Models.GoImport.Examples

@[expose] public section

namespace Models.GoImport

open Models.GoLex

-- Check both directions together so kernel reduction can share the token stream.
theorem golden_of_paired {g : Mitos.GoldenFile} (es : List Entry)
    (hf : g.facts = es.map fact)
    (both : (∀ i < (tokens g.file.toList).length, ImportPath (tokens g.file.toList) i →
      ((tokens g.file.toList)[i]?.bind Token.path?).all (fun e => decide (e ∈ es)) = true)
    ∧ (∀ e ∈ es, ∃ i < (tokens g.file.toList).length,
      ImportPath (tokens g.file.toList) i ∧
        (tokens g.file.toList)[i]?.bind Token.path? = some e)) :
    (∀ f, model.Holds g.file f ↔ f ∈ g.facts) ∧
    (∀ f ∈ g.facts, f.span.text g.file.toList = some f.ident.key.toList) := by
  exact golden_of_entries es hf both.1 both.2

theorem model.adequate : model.Adequate model.examples := by
  have all : ∀ g ∈ model.examples.golden,
      (∀ f, model.Holds g.file f ↔ f ∈ g.facts) ∧
      (∀ f ∈ g.facts, f.span.text g.file.toList = some f.ident.key.toList) := by
    simp only [model.examples, List.forall_mem_cons]
    refine ⟨
      golden_of_paired (g := singleImport) [(19, "fmt".toList)] ?_ ?_,
      golden_of_paired (g := groupImport)
        [(25, "fmt".toList), (32, "net/http".toList), (45, "github.com/spf13/cobra".toList)] ?_ ?_,
      golden_of_paired (g := aliasedImports)
        [(24, "embed".toList), (35, "strings".toList), (48, "fmt".toList), (66, "math".toList),
          (82, "os".toList)] ?_ ?_,
      golden_of_paired (g := cgoPreamble) [(64, "C".toList), (76, "unsafe".toList)] ?_ ?_,
      golden_of_paired (g := importInCommentOrString) [(75, "strings".toList)] ?_ ?_,
      golden_of_paired (g := escapedPathIsNotRead) [(49, "os".toList)] ?_ ?_,
      golden_of_paired (g := rawPathWithCarriageReturnIsNotRead) [(32, "c".toList)] ?_ ?_,
      golden_of_paired (g := nonAsciiPath) [(19, "example.com/café".toList), (46, "é".toList)] ?_ ?_,
      golden_of_paired (g := crlfLines) [(25, "crlf/one".toList), (38, "crlf/two".toList)] ?_ ?_,
      golden_of_paired (g := buildTag) [(41, "os".toList)] ?_ ?_,
      golden_of_paired (g := commentsBetweenTokens) [(37, "a".toList), (64, "b".toList)] ?_ ?_,
      golden_of_paired (g := separatorsAreOptional)
        [(19, "a".toList), (23, "b".toList), (34, "c".toList)] ?_ ?_,
      golden_of_paired (g := emptyPathIsNotRead) [(29, "x".toList)] ?_ ?_,
      golden_of_paired (g := stringsAfterImportsAreNotPaths)
        [(20, "a".toList), (32, "b".toList)] ?_ ?_,
      golden_of_paired (g := noImports) [] rfl ?_,
      golden_of_paired (g := importLikeNames) [] rfl ?_,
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
  exact ⟨fun g hg => (all g hg).1, fun g hg => (all g hg).2,
    fun _ _ ⟨_, _, hf⟩ => hf ▸ .head _, singleImport, (.head _),
    noImports, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))), _, .head _, fun _ h => absurd h List.not_mem_nil⟩

end Models.GoImport
