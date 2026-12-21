module

public import Mitos.Core
public import Models.GhaUses
public import Models.GhaUses.Examples

@[expose] public section

/-!
# Adequacy of the GhaUses model  (pinned in models.lock)

The model agrees exactly with its golden files. Each golden file's facts are the model's entries
at the spans the golden file lists, and every key is the text of its span.
-/

namespace Models.GhaUses

theorem golden_of_entries {g : Mitos.GoldenFile} (es : List Entry)
    (hr : entries g.file = es) (hf : g.facts = es.map toFact) :
    (∀ f, model.Holds g.file f ↔ f ∈ g.facts) ∧
    (∀ f ∈ g.facts, f.span.text g.file.toList = some f.ident.key.toList) := by
  have h : facts g.file = g.facts := by
    rw [hf, ← hr, facts, entries, factsFrom_eq_map]
  refine ⟨fun f => ?_, fun f hm => facts_anchored (h ▸ hm)⟩
  rw [← h]
  exact reads_iff

-- Expose the characters of the source and span prefixes before kernel reduction.
-- Otherwise each checker repeatedly decodes the same UTF-8 literals while scanning the file.
theorem adequate_wholeWorkflow :
    (∀ f, model.Holds wholeWorkflow.file f ↔ f ∈ wholeWorkflow.facts) ∧
    (∀ f ∈ wholeWorkflow.facts, f.span.text wholeWorkflow.file.toList = some f.ident.key.toList) :=
  golden_of_entries (g := wholeWorkflow)
    [(42, "octo-org/shared/.github/workflows/build.yml@v1".toList), (216, "actions/checkout@v4".toList), (267, "actions/setup-go@v5".toList)]
    (by
      simp only [wholeWorkflow, entries]
      repeat rw [String.toList_ofList]
      decide +kernel)
    (by
      simp [wholeWorkflow, toFact] <;> unfold Mitos.Span.after <;>
        repeat rw [String.toList_ofList]
      all_goals decide +kernel)

theorem adequate_commentedOutLine :
    (∀ f, model.Holds commentedOutLine.file f ↔ f ∈ commentedOutLine.facts) ∧
    (∀ f ∈ commentedOutLine.facts, f.span.text commentedOutLine.file.toList = some f.ident.key.toList) :=
  golden_of_entries (g := commentedOutLine) []
    (by
      simp only [commentedOutLine, entries]
      repeat rw [String.toList_ofList]
      decide +kernel) rfl

theorem adequate_quotedValues :
    (∀ f, model.Holds quotedValues.file f ↔ f ∈ quotedValues.facts) ∧
    (∀ f ∈ quotedValues.facts, f.span.text quotedValues.file.toList = some f.ident.key.toList) :=
  golden_of_entries (g := quotedValues)
    [(37, "actions/checkout@v4".toList), (73, "actions/cache@v4".toList), (106, "./.github/actions/setup".toList)]
    (by
      simp only [quotedValues, entries]
      repeat rw [String.toList_ofList]
      decide +kernel)
    (by
      simp [quotedValues, toFact] <;> unfold Mitos.Span.after <;>
        repeat rw [String.toList_ofList]
      all_goals decide +kernel)

theorem adequate_blockScalarIsText :
    (∀ f, model.Holds blockScalarIsText.file f ↔ f ∈ blockScalarIsText.facts) ∧
    (∀ f ∈ blockScalarIsText.facts, f.span.text blockScalarIsText.file.toList = some f.ident.key.toList) :=
  golden_of_entries (g := blockScalarIsText)
    [(111, "actions/checkout@v4".toList), (191, "actions/cache@v4".toList)]
    (by
      simp only [blockScalarIsText, entries]
      repeat rw [String.toList_ofList]
      decide +kernel)
    (by
      simp [blockScalarIsText, toFact] <;> unfold Mitos.Span.after <;>
        repeat rw [String.toList_ofList]
      all_goals decide +kernel)

theorem adequate_sameIndentSequence :
    (∀ f, model.Holds sameIndentSequence.file f ↔ f ∈ sameIndentSequence.facts) ∧
    (∀ f ∈ sameIndentSequence.facts, f.span.text sameIndentSequence.file.toList = some f.ident.key.toList) :=
  golden_of_entries (g := sameIndentSequence)
    [(34, "actions/checkout@v4".toList), (81, "actions/setup-go@v5".toList)]
    (by
      simp only [sameIndentSequence, entries]
      repeat rw [String.toList_ofList]
      decide +kernel)
    (by
      simp [sameIndentSequence, toFact] <;> unfold Mitos.Span.after <;>
        repeat rw [String.toList_ofList]
      all_goals decide +kernel)

theorem adequate_commentsAfterValue :
    (∀ f, model.Holds commentsAfterValue.file f ↔ f ∈ commentsAfterValue.facts) ∧
    (∀ f ∈ commentsAfterValue.facts, f.span.text commentsAfterValue.file.toList = some f.ident.key.toList) :=
  golden_of_entries (g := commentsAfterValue)
    [(36, "actions/checkout@v4".toList), (79, "actions/cache@v4#frag".toList), (116, "actions/setup-go@v5".toList)]
    (by
      simp only [commentsAfterValue, entries]
      repeat rw [String.toList_ofList]
      decide +kernel)
    (by
      simp [commentsAfterValue, toFact] <;> unfold Mitos.Span.after <;>
        repeat rw [String.toList_ofList]
      all_goals decide +kernel)

theorem adequate_charOffsetNotByteOffset :
    (∀ f, model.Holds charOffsetNotByteOffset.file f ↔ f ∈ charOffsetNotByteOffset.facts) ∧
    (∀ f ∈ charOffsetNotByteOffset.facts, f.span.text charOffsetNotByteOffset.file.toList = some f.ident.key.toList) :=
  golden_of_entries (g := charOffsetNotByteOffset)
    [(58, "./.github/actions/é".toList), (93, "actions/checkout@v4".toList)]
    (by
      simp only [charOffsetNotByteOffset, entries]
      repeat rw [String.toList_ofList]
      decide +kernel)
    (by
      simp [charOffsetNotByteOffset, toFact] <;> unfold Mitos.Span.after <;>
        repeat rw [String.toList_ofList]
      all_goals decide +kernel)

theorem adequate_flowIsNotRead :
    (∀ f, model.Holds flowIsNotRead.file f ↔ f ∈ flowIsNotRead.facts) ∧
    (∀ f ∈ flowIsNotRead.facts, f.span.text flowIsNotRead.file.toList = some f.ident.key.toList) :=
  golden_of_entries (g := flowIsNotRead) []
    (by
      simp only [flowIsNotRead, entries]
      repeat rw [String.toList_ofList]
      decide +kernel) rfl

theorem adequate_anchorAndAliasAreNotRead :
    (∀ f, model.Holds anchorAndAliasAreNotRead.file f ↔ f ∈ anchorAndAliasAreNotRead.facts) ∧
    (∀ f ∈ anchorAndAliasAreNotRead.facts, f.span.text anchorAndAliasAreNotRead.file.toList = some f.ident.key.toList) :=
  golden_of_entries (g := anchorAndAliasAreNotRead) []
    (by
      simp only [anchorAndAliasAreNotRead, entries]
      repeat rw [String.toList_ofList]
      decide +kernel) rfl

theorem adequate_blockScalarValueIsNotRead :
    (∀ f, model.Holds blockScalarValueIsNotRead.file f ↔ f ∈ blockScalarValueIsNotRead.facts) ∧
    (∀ f ∈ blockScalarValueIsNotRead.facts, f.span.text blockScalarValueIsNotRead.file.toList = some f.ident.key.toList) :=
  golden_of_entries (g := blockScalarValueIsNotRead) []
    (by
      simp only [blockScalarValueIsNotRead, entries]
      repeat rw [String.toList_ofList]
      decide +kernel) rfl

theorem adequate_escapesAreNotRead :
    (∀ f, model.Holds escapesAreNotRead.file f ↔ f ∈ escapesAreNotRead.facts) ∧
    (∀ f ∈ escapesAreNotRead.facts, f.span.text escapesAreNotRead.file.toList = some f.ident.key.toList) :=
  golden_of_entries (g := escapesAreNotRead) []
    (by
      simp only [escapesAreNotRead, entries]
      repeat rw [String.toList_ofList]
      decide +kernel) rfl

theorem adequate_crlfLines :
    (∀ f, model.Holds crlfLines.file f ↔ f ∈ crlfLines.facts) ∧
    (∀ f ∈ crlfLines.facts, f.span.text crlfLines.file.toList = some f.ident.key.toList) :=
  golden_of_entries (g := crlfLines)
    [(39, "actions/checkout@v4".toList), (75, "actions/cache@v4".toList)]
    (by
      simp only [crlfLines, entries]
      repeat rw [String.toList_ofList]
      decide +kernel)
    (by
      simp [crlfLines, toFact] <;> unfold Mitos.Span.after <;>
        repeat rw [String.toList_ofList]
      all_goals decide +kernel)

theorem adequate_emptyValueIsNotRead :
    (∀ f, model.Holds emptyValueIsNotRead.file f ↔ f ∈ emptyValueIsNotRead.facts) ∧
    (∀ f ∈ emptyValueIsNotRead.facts, f.span.text emptyValueIsNotRead.file.toList = some f.ident.key.toList) :=
  golden_of_entries (g := emptyValueIsNotRead) []
    (by
      simp only [emptyValueIsNotRead, entries]
      repeat rw [String.toList_ofList]
      decide +kernel) rfl

theorem adequate_onlyJobsAndStepsAreRead :
    (∀ f, model.Holds onlyJobsAndStepsAreRead.file f ↔ f ∈ onlyJobsAndStepsAreRead.facts) ∧
    (∀ f ∈ onlyJobsAndStepsAreRead.facts, f.span.text onlyJobsAndStepsAreRead.file.toList = some f.ident.key.toList) :=
  golden_of_entries (g := onlyJobsAndStepsAreRead)
    [(231, "./.github/workflows/b.yml".toList)]
    (by
      simp only [onlyJobsAndStepsAreRead, entries]
      repeat rw [String.toList_ofList]
      decide +kernel)
    (by
      simp [onlyJobsAndStepsAreRead, toFact] <;> unfold Mitos.Span.after <;>
        repeat rw [String.toList_ofList]
      all_goals decide +kernel)

theorem adequate_keyMustBeExactlyUses :
    (∀ f, model.Holds keyMustBeExactlyUses.file f ↔ f ∈ keyMustBeExactlyUses.facts) ∧
    (∀ f ∈ keyMustBeExactlyUses.facts, f.span.text keyMustBeExactlyUses.file.toList = some f.ident.key.toList) :=
  golden_of_entries (g := keyMustBeExactlyUses)
    [(36, "actions/checkout@v4".toList)]
    (by
      simp only [keyMustBeExactlyUses, entries]
      repeat rw [String.toList_ofList]
      decide +kernel)
    (by
      simp [keyMustBeExactlyUses, toFact] <;> unfold Mitos.Span.after <;>
        repeat rw [String.toList_ofList]
      all_goals decide +kernel)

theorem adequate_blockKeepsDeeperLinesOnly :
    (∀ f, model.Holds blockKeepsDeeperLinesOnly.file f ↔ f ∈ blockKeepsDeeperLinesOnly.facts) ∧
    (∀ f ∈ blockKeepsDeeperLinesOnly.facts, f.span.text blockKeepsDeeperLinesOnly.file.toList = some f.ident.key.toList) :=
  golden_of_entries (g := blockKeepsDeeperLinesOnly)
    [(70, "actions/checkout@v4".toList), (177, "actions/cache@v4".toList)]
    (by
      simp only [blockKeepsDeeperLinesOnly, entries]
      repeat rw [String.toList_ofList]
      decide +kernel)
    (by
      simp [blockKeepsDeeperLinesOnly, toFact] <;> unfold Mitos.Span.after <;>
        repeat rw [String.toList_ofList]
      all_goals decide +kernel)

theorem model.adequate : model.Adequate model.examples := by
  have all : ∀ g ∈ model.examples.golden,
      (∀ f, model.Holds g.file f ↔ f ∈ g.facts) ∧
      (∀ f ∈ g.facts, f.span.text g.file.toList = some f.ident.key.toList) := by
    intro g hg
    simp only [model.examples, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact adequate_wholeWorkflow
    · exact adequate_commentedOutLine
    · exact adequate_quotedValues
    · exact adequate_blockScalarIsText
    · exact adequate_sameIndentSequence
    · exact adequate_commentsAfterValue
    · exact adequate_charOffsetNotByteOffset
    · exact adequate_flowIsNotRead
    · exact adequate_anchorAndAliasAreNotRead
    · exact adequate_blockScalarValueIsNotRead
    · exact adequate_escapesAreNotRead
    · exact adequate_crlfLines
    · exact adequate_emptyValueIsNotRead
    · exact adequate_onlyJobsAndStepsAreRead
    · exact adequate_keyMustBeExactlyUses
    · exact adequate_blockKeepsDeeperLinesOnly
  exact ⟨fun g hg => (all g hg).1, fun g hg => (all g hg).2, fun _ _ => reads_declared,
    wholeWorkflow, .head _,
    commentedOutLine, .tail _ (.head _), _, .head _, fun _ h => absurd h List.not_mem_nil⟩

end Models.GhaUses
