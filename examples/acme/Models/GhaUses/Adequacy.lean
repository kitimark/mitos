module

public import Mitos.Core
public import Models.GhaUses
public import Models.GhaUses.Examples

@[expose] public section

/-!
# Adequacy of the GhaUses model

The model agrees exactly with its golden files: each golden file's observations are the model's
entries at the spans the golden file lists.
-/

namespace Models.GhaUses

theorem exact_of_entries {g : Mitos.GoldenFile} (es : List Entry) (hr : entries g.file = es)
    (hf : g.observations = es.map observation) :
    ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  intro o
  rw [holds_iff, hf, ← hr]
  rfl

set_option maxRecDepth 4000 in
theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  simp only [model.examples, List.forall_mem_cons]
  refine ⟨
    exact_of_entries (g := wholeWorkflow)
      [(42, "octo-org/shared/.github/workflows/build.yml@v1".toList),
        (216, "actions/checkout@v4".toList),
        (267, "actions/setup-go@v5".toList)] ?_ rfl,
    exact_of_entries (g := commentedOutLine) [] ?_ rfl,
    exact_of_entries (g := quotedValues)
      [(37, "actions/checkout@v4".toList),
        (73, "actions/cache@v4".toList),
        (106, "./.github/actions/setup".toList)] ?_ rfl,
    exact_of_entries (g := blockScalarIsText)
      [(111, "actions/checkout@v4".toList),
        (191, "actions/cache@v4".toList)] ?_ rfl,
    exact_of_entries (g := sameIndentSequence)
      [(34, "actions/checkout@v4".toList),
        (81, "actions/setup-go@v5".toList)] ?_ rfl,
    exact_of_entries (g := commentsAfterValue)
      [(36, "actions/checkout@v4".toList),
        (79, "actions/cache@v4#frag".toList),
        (116, "actions/setup-go@v5".toList)] ?_ rfl,
    exact_of_entries (g := charOffsetNotByteOffset)
      [(58, "./.github/actions/é".toList),
        (93, "actions/checkout@v4".toList)] ?_ rfl,
    exact_of_entries (g := flowIsNotRead) [] ?_ rfl,
    exact_of_entries (g := anchorAndAliasAreNotRead) [] ?_ rfl,
    exact_of_entries (g := blockScalarValueIsNotRead) [] ?_ rfl,
    exact_of_entries (g := escapesAreNotRead) [] ?_ rfl,
    exact_of_entries (g := crlfLines)
      [(39, "actions/checkout@v4".toList),
        (75, "actions/cache@v4".toList)] ?_ rfl,
    exact_of_entries (g := emptyValueIsNotRead) [] ?_ rfl,
    exact_of_entries (g := onlyJobsAndStepsAreRead)
      [(231, "./.github/workflows/b.yml".toList)] ?_ rfl,
    exact_of_entries (g := keyMustBeExactlyUses)
      [(36, "actions/checkout@v4".toList)] ?_ rfl,
    exact_of_entries (g := blockKeepsDeeperLinesOnly)
      [(70, "actions/checkout@v4".toList),
        (177, "actions/cache@v4".toList)] ?_ rfl,
    fun _ h => absurd h List.not_mem_nil⟩
  -- Expose the source as characters before kernel reduction, which decodes its UTF-8 once.
  all_goals
    simp only [wholeWorkflow, commentedOutLine, quotedValues, blockScalarIsText, sameIndentSequence,
      commentsAfterValue, charOffsetNotByteOffset, flowIsNotRead, anchorAndAliasAreNotRead,
      blockScalarValueIsNotRead, escapesAreNotRead, crlfLines, emptyValueIsNotRead,
      onlyJobsAndStepsAreRead, keyMustBeExactlyUses, blockKeepsDeeperLinesOnly, entries]
    repeat rw [String.toList_ofList]
    decide +kernel

theorem uses_meant (before value : String) : (uses before value).Meant types :=
  ⟨congrArg some (congrArg (Mitos.Identity.mk "gha-uses") (by simp)), rfl⟩

theorem model.adequate : model.Adequate model.examples where
  typesOk := by decide
  exact := exact
  meant := by
    simp only [model.examples, List.forall_mem_cons, wholeWorkflow, commentedOutLine, quotedValues,
      blockScalarIsText, sameIndentSequence, commentsAfterValue, charOffsetNotByteOffset,
      flowIsNotRead, anchorAndAliasAreNotRead, blockScalarValueIsNotRead, escapesAreNotRead,
      crlfLines, emptyValueIsNotRead, onlyJobsAndStepsAreRead, keyMustBeExactlyUses,
      blockKeepsDeeperLinesOnly, model, uses_meant, List.not_mem_nil, false_implies, implies_true,
      and_true]
  read := fun g hg o ho => observations_read (holds_iff.1 ((exact g hg o).2 ho))
  conforms := by
    rintro s o ⟨e, -, rfl⟩
    exact conforms e
  siteUnique := by
    rintro s a b ⟨e, he, rfl⟩ ⟨e', he', rfl⟩ - h
    simp only [model, site_observation, Option.map_some, Option.some.injEq] at h
    rw [entries_unique (reads_iff.1 he) (reads_iff.1 he') h]
  shown := by
    intro t ht sh hsh
    cases List.mem_singleton.1 ht
    cases List.mem_singleton.1 hsh
    exact ⟨wholeWorkflow, .head _, _, .head _, rfl, rfl⟩
  grouped := by
    intro t ht sh hsh n hn hne
    cases List.mem_singleton.1 ht
    cases List.mem_singleton.1 hsh
    exact absurd (List.mem_singleton.1 hn) hne
  told_apart := ⟨wholeWorkflow, .head _, commentedOutLine, .tail _ (.head _), _, .head _,
    fun _ h => absurd h List.not_mem_nil⟩

end Models.GhaUses
