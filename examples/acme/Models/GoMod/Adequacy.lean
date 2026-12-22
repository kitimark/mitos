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
  have all : ∀ g ∈ model.examples.golden,
      (∀ f, model.Holds g.file f ↔ f ∈ g.facts) ∧
      (∀ f ∈ g.facts, f.span.text g.file.toList = some f.ident.key.toList) := by
    simp only [model.examples, List.forall_mem_cons]
    refine ⟨
      golden_of_entries (g := wholeFile)
        [(.provides, 7, "example.com/app".toList), (.requires, 44, "example.com/lib".toList),
          (.requires, 69, "example.com/util".toList)] ?_ ?_,
      golden_of_entries (g := commentedOutLine) [] ?_ rfl,
      golden_of_entries (g := excludeBlockIsNotRequired)
        [(.requires, 11, "example.com/lib".toList)] ?_ ?_,
      golden_of_entries (g := moduleBlock) [(.provides, 10, "example.com/app".toList)] ?_ ?_,
      golden_of_entries (g := quotedPath)
        [(.requires, 9, "example.com/lib".toList), (.requires, 41, "example.com/util".toList)] ?_ ?_,
      golden_of_entries (g := wrongArgumentCount) [] ?_ rfl,
      golden_of_entries (g := commentTouchingPath) [(.provides, 7, "example.com/app".toList)] ?_ ?_,
      golden_of_entries (g := carriageReturnIsNotInPath)
        [(.provides, 7, "example.com/app".toList), (.requires, 32, "example.com/lib".toList)] ?_ ?_,
      golden_of_entries (g := parenTouchingVerb) [(.requires, 10, "example.com/lib".toList)] ?_ ?_,
      golden_of_entries (g := charOffsetNotByteOffset) [(.requires, 17, "example.com/é".toList)] ?_ ?_,
      golden_of_entries (g := lonePunctuationIsNotAPath) [] ?_ rfl,
      golden_of_entries (g := quoteInsidePath) [] ?_ rfl,
      golden_of_entries (g := quotedModulePath) [(.provides, 8, "example.com/app".toList)] ?_ ?_,
      golden_of_entries (g := quotesHoldOneToken)
        [(.requires, 9, "example.com/my lib//(x)".toList)] ?_ ?_,
      golden_of_entries (g := quoteTouchingVersion) [(.requires, 9, "example.com/lib".toList)] ?_ ?_,
      golden_of_entries (g := escapedPathIsNotRead) [] ?_ rfl,
      golden_of_entries (g := emptyQuotesAreNotAPath) [] ?_ rfl,
      golden_of_entries (g := quotedVerbIsNotAVerb) [] ?_ rfl,
      golden_of_entries (g := unclosedQuoteIsNotAPath) [] ?_ rfl,
      golden_of_entries (g := quoteInsideWordOpensNoString) [] ?_ rfl,
      golden_of_entries (g := backquotedPathIsNotRead) [] ?_ rfl,
      golden_of_entries (g := doubleQuoteInsidePath) [] ?_ rfl,
      golden_of_entries (g := singleQuotedPathIsNotRead) [] ?_ rfl,
      fun _ h => absurd h List.not_mem_nil⟩
    -- Expose the source and span prefixes as characters before kernel reduction.
    -- This avoids decoding the same UTF-8 literals on each pass over a file.
    all_goals
      simp only [wholeFile, commentedOutLine, excludeBlockIsNotRequired, moduleBlock, quotedPath,
        wrongArgumentCount, commentTouchingPath, carriageReturnIsNotInPath, parenTouchingVerb,
        charOffsetNotByteOffset, lonePunctuationIsNotAPath, quoteInsidePath, quotedModulePath,
        quotesHoldOneToken, quoteTouchingVersion, escapedPathIsNotRead, emptyQuotesAreNotAPath,
        quotedVerbIsNotAVerb, unclosedQuoteIsNotAPath, quoteInsideWordOpensNoString,
        backquotedPathIsNotRead, doubleQuoteInsidePath, singleQuotedPathIsNotRead, entries, readings]
    all_goals
      try
        unfold fact
        simp <;> unfold Mitos.Span.after
    all_goals
      repeat rw [String.toList_ofList]
      decide +kernel
  exact ⟨fun g hg => (all g hg).1, fun g hg => (all g hg).2, fun _ _ => facts_declared,
    wholeFile, .head _,
    commentedOutLine, .tail _ (.head _), _, .head _, fun _ h => absurd h List.not_mem_nil⟩

end Models.GoMod
