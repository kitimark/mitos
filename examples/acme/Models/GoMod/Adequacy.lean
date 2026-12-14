module

public import Mitos.Core
public import Models.GoMod
public import Models.GoMod.Examples

@[expose] public section

namespace Models.GoMod

theorem golden_of_entries {g : Mitos.GoldenFile} (es : List Entry)
    (hr : entries g.file = es) (hf : g.facts = es.map fact) :
    (∀ f, model.Holds g.file f ↔ f ∈ g.facts) ∧
    (∀ f ∈ g.facts, f.span.text g.file.toList = some f.ident.key.toList) := by
  have h : facts g.file = g.facts := by rw [hf, ← hr]; rfl
  refine ⟨fun f => ?_, fun f hm => facts_anchored (h ▸ hm)⟩
  show f ∈ facts g.file ↔ f ∈ g.facts
  rw [h]

theorem model.adequate : model.Adequate model.examples := by
  have h1 := golden_of_entries (g := wholeFile)
    [(.provides, 7, "example.com/app".toList), (.requires, 44, "example.com/lib".toList),
      (.requires, 69, "example.com/util".toList)]
    (by decide +kernel) (by simp [wholeFile, fact] <;> decide +kernel)
  have h2 := golden_of_entries (g := commentedOutLine) [] (by decide +kernel) rfl
  have h3 := golden_of_entries (g := excludeBlockIsNotRequired)
    [(.requires, 11, "example.com/lib".toList)]
    (by decide +kernel) (by simp [excludeBlockIsNotRequired, fact] <;> decide +kernel)
  have h4 := golden_of_entries (g := moduleBlock)
    [(.provides, 10, "example.com/app".toList)]
    (by decide +kernel) (by simp [moduleBlock, fact] <;> decide +kernel)
  have h5 := golden_of_entries (g := quotedPath)
    [(.requires, 9, "example.com/lib".toList), (.requires, 41, "example.com/util".toList)]
    (by decide +kernel) (by simp [quotedPath, fact] <;> decide +kernel)
  have h6 := golden_of_entries (g := wrongArgumentCount) [] (by decide +kernel) rfl
  have h7 := golden_of_entries (g := commentTouchingPath)
    [(.provides, 7, "example.com/app".toList)]
    (by decide +kernel) (by simp [commentTouchingPath, fact] <;> decide +kernel)
  have h8 := golden_of_entries (g := carriageReturnIsNotInPath)
    [(.provides, 7, "example.com/app".toList), (.requires, 32, "example.com/lib".toList)]
    (by decide +kernel) (by simp [carriageReturnIsNotInPath, fact] <;> decide +kernel)
  have h9 := golden_of_entries (g := parenTouchingVerb)
    [(.requires, 10, "example.com/lib".toList)]
    (by decide +kernel) (by simp [parenTouchingVerb, fact] <;> decide +kernel)
  have h10 := golden_of_entries (g := charOffsetNotByteOffset)
    [(.requires, 17, "example.com/é".toList)]
    (by decide +kernel) (by simp [charOffsetNotByteOffset, fact] <;> decide +kernel)
  have h11 := golden_of_entries (g := lonePunctuationIsNotAPath) [] (by decide +kernel) rfl
  have h12 := golden_of_entries (g := quoteInsidePath) [] (by decide +kernel) rfl
  have h13 := golden_of_entries (g := quotedModulePath)
    [(.provides, 8, "example.com/app".toList)]
    (by decide +kernel) (by simp [quotedModulePath, fact] <;> decide +kernel)
  have h14 := golden_of_entries (g := quotesHoldOneToken)
    [(.requires, 9, "example.com/my lib//(x)".toList)]
    (by decide +kernel) (by simp [quotesHoldOneToken, fact] <;> decide +kernel)
  have h15 := golden_of_entries (g := quoteTouchingVersion)
    [(.requires, 9, "example.com/lib".toList)]
    (by decide +kernel) (by simp [quoteTouchingVersion, fact] <;> decide +kernel)
  have h16 := golden_of_entries (g := escapedPathIsNotRead) [] (by decide +kernel) rfl
  have h17 := golden_of_entries (g := emptyQuotesAreNotAPath) [] (by decide +kernel) rfl
  have h18 := golden_of_entries (g := quotedVerbIsNotAVerb) [] (by decide +kernel) rfl
  have h19 := golden_of_entries (g := unclosedQuoteIsNotAPath) [] (by decide +kernel) rfl
  have h20 := golden_of_entries (g := quoteInsideWordOpensNoString) [] (by decide +kernel) rfl
  have h21 := golden_of_entries (g := backquotedPathIsNotRead) [] (by decide +kernel) rfl
  have h22 := golden_of_entries (g := doubleQuoteInsidePath) [] (by decide +kernel) rfl
  have h23 := golden_of_entries (g := singleQuotedPathIsNotRead) [] (by decide +kernel) rfl
  have all : ∀ g ∈ model.examples.golden,
      (∀ f, model.Holds g.file f ↔ f ∈ g.facts) ∧
      (∀ f ∈ g.facts, f.span.text g.file.toList = some f.ident.key.toList) := by
    intro g hg
    simp only [model.examples, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact h17
    · exact h18
    · exact h19
    · exact h20
    · exact h21
    · exact h22
    · exact h23
  exact ⟨fun g hg => (all g hg).1, fun g hg => (all g hg).2, wholeFile, .head _,
    commentedOutLine, .tail _ (.head _), _, .head _, fun _ h => absurd h List.not_mem_nil⟩

end Models.GoMod
