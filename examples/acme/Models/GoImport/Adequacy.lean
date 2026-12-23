module

public import Mitos.Core
public import Models.GoImport
public import Models.GoImport.Examples

@[expose] public section

namespace Models.GoImport

open Models.GoLex

theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  simp only [model.examples, List.forall_mem_cons]
  refine ⟨
    exact_of_entries (g := singleImport)
      [⟨none, (19, "fmt".toList)⟩] rfl ?_,
    exact_of_entries (g := groupImport)
      [⟨none, (25, "fmt".toList)⟩,
        ⟨none, (32, "net/http".toList)⟩,
        ⟨none, (45, "github.com/spf13/cobra".toList)⟩] rfl ?_,
    exact_of_entries (g := aliasedImports)
      [⟨some (21, "_".toList), (24, "embed".toList)⟩,
        ⟨some (32, ".".toList), (35, "strings".toList)⟩,
        ⟨some (45, "f".toList), (48, "fmt".toList)⟩,
        ⟨some (63, "m".toList), (66, "math".toList)⟩,
        ⟨some (79, ".".toList), (82, "os".toList)⟩] rfl ?_,
    exact_of_entries (g := cgoPreamble)
      [⟨none, (64, "C".toList)⟩,
        ⟨none, (76, "unsafe".toList)⟩] rfl ?_,
    exact_of_entries (g := importInCommentOrString)
      [⟨none, (75, "strings".toList)⟩] rfl ?_,
    exact_of_entries (g := escapedPathIsNotRead)
      [⟨none, (49, "os".toList)⟩] rfl ?_,
    exact_of_entries (g := rawPathWithCarriageReturnIsNotRead)
      [⟨none, (32, "c".toList)⟩] rfl ?_,
    exact_of_entries (g := nonAsciiPath)
      [⟨none, (19, "example.com/café".toList)⟩,
        ⟨none, (46, "é".toList)⟩] rfl ?_,
    exact_of_entries (g := crlfLines)
      [⟨none, (25, "crlf/one".toList)⟩,
        ⟨none, (38, "crlf/two".toList)⟩] rfl ?_,
    exact_of_entries (g := buildTag)
      [⟨none, (41, "os".toList)⟩] rfl ?_,
    exact_of_entries (g := commentsBetweenTokens)
      [⟨some (26, "x".toList), (37, "a".toList)⟩,
        ⟨none, (64, "b".toList)⟩] rfl ?_,
    exact_of_entries (g := separatorsAreOptional)
      [⟨none, (19, "a".toList)⟩,
        ⟨none, (23, "b".toList)⟩,
        ⟨none, (34, "c".toList)⟩] rfl ?_,
    exact_of_entries (g := emptyPathIsNotRead)
      [⟨none, (29, "x".toList)⟩] rfl ?_,
    exact_of_entries (g := stringsAfterImportsAreNotPaths)
      [⟨none, (20, "a".toList)⟩,
        ⟨none, (32, "b".toList)⟩] rfl ?_,
    exact_of_entries (g := noImports) [] rfl ?_,
    exact_of_entries (g := importLikeNames) [] rfl ?_,
    fun _ h => absurd h List.not_mem_nil⟩
  -- Expose the source as characters before kernel reduction, which decodes its UTF-8 once.
  all_goals
    simp only [singleImport, groupImport, aliasedImports, cgoPreamble, importInCommentOrString,
      escapedPathIsNotRead, rawPathWithCarriageReturnIsNotRead, nonAsciiPath, crlfLines, buildTag,
      commentsBetweenTokens, separatorsAreOptional, emptyPathIsNotRead,
      stringsAfterImportsAreNotPaths, noImports, importLikeNames]
    repeat rw [String.toList_ofList]
    decide +kernel

theorem imports_meant (before package : String) : (imports before package).Meant types :=
  ⟨congrArg some (congrArg (Mitos.Identity.mk "go-package") (by simp)), rfl⟩

theorem importsAs_meant (before alias between package : String) :
    (importsAs before alias between package).Meant types :=
  ⟨congrArg some (congrArg (Mitos.Identity.mk "go-package") (by simp)), rfl⟩

theorem model.adequate : model.Adequate model.examples where
  typesOk := by decide
  exact := exact
  meant := by
    simp only [model.examples, List.forall_mem_cons, singleImport, groupImport, aliasedImports,
      cgoPreamble, importInCommentOrString, escapedPathIsNotRead,
      rawPathWithCarriageReturnIsNotRead, nonAsciiPath, crlfLines, buildTag, commentsBetweenTokens,
      separatorsAreOptional, emptyPathIsNotRead, stringsAfterImportsAreNotPaths, noImports,
      importLikeNames, model, imports_meant, importsAs_meant, List.not_mem_nil, false_implies,
      implies_true, and_true]
  read := by
    intro g hg o ho
    obtain ⟨e, he, rfl⟩ := (exact g hg o).2 ho
    exact imports_read he
  conforms := by
    rintro s o ⟨e, -, rfl⟩
    exact conforms e
  siteUnique := by
    rintro s a b ⟨e, he, rfl⟩ ⟨e', he', rfl⟩ - h
    simp only [model, site_observation, Option.map_some, Option.some.injEq] at h
    rw [imports_unique he he' h]
  shown := by
    intro t ht sh hsh
    cases List.mem_singleton.1 ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
    rcases hsh with rfl | rfl
    · exact ⟨singleImport, .head _, _, .head _, rfl, rfl⟩
    · exact ⟨aliasedImports, .tail _ (.tail _ (.head _)), _, .head _, rfl, rfl⟩
  grouped := by
    intro t ht sh hsh n hn hne
    cases List.mem_singleton.1 ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
    rcases hsh with rfl | rfl
    · exact absurd (List.mem_singleton.1 hn) hne
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · have spans : (21 : Nat) ≠ 32 := by decide
        refine .inl ⟨aliasedImports, .tail _ (.tail _ (.head _)), _, .head _, _, .tail _ (.head _),
          fun h => ?_, rfl, rfl, rfl, rfl, .inl fun h => ?_⟩
        · exact spans (congrArg (fun o => ((o.field? "alias").map (·.span.start)).getD 0) h)
        · exact spans (congrArg (fun s => (s.map (·.start)).getD 0) h)
      · exact absurd rfl hne
  told_apart := ⟨singleImport, .head _, noImports, by simp only [model.examples, List.mem_cons,
    true_or, or_true], _, .head _, fun _ h => absurd h List.not_mem_nil⟩

end Models.GoImport
