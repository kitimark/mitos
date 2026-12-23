module

public import Mitos.Core
public import Models.DeployBinding
public import Models.DeployBinding.Examples

@[expose] public section

namespace Models.DeployBinding

set_option maxRecDepth 4000 in
theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  simp only [model.examples, List.forall_mem_cons]
  refine ⟨
    exact_of_entries (g := runsProgram)
      [.workload (32, "production".toList) (54, "checkout".toList)
          (96, "example.test/shop/cmd/checkout".toList)] rfl ?_,
    exact_of_entries (g := twoBindings)
      [.binding (13, "production".toList) (34, "checkout".toList)
          (58, "STATUS_ADDR".toList) (83, "north".toList),
        .binding (13, "production".toList) (34, "checkout".toList)
          (99, "AUDIT_ADDR".toList) (123, "south".toList)] rfl ?_,
    exact_of_entries (g := sameKeyTwice)
      [.binding (13, "production".toList) (34, "checkout".toList)
          (58, "ADDR".toList) (76, "north".toList),
        .binding (13, "production".toList) (34, "checkout".toList)
          (92, "ADDR".toList) (110, "south".toList),
        .binding (13, "production".toList) (34, "checkout".toList)
          (126, "ADDR".toList) (144, "north".toList)] rfl ?_,
    exact_of_entries (g := bytesNotCharacters)
      [.binding (18, "production".toList) (39, "checkout".toList)
          (63, "STATUS_ADDR".toList) (119, "north".toList)] rfl ?_,
    exact_of_entries (g := itemGaps)
      [.itemGap (13, "production".toList) (34, "checkout".toList)
          (58, "A".toList) (64, "value:".toList),
        .itemGap (13, "production".toList) (34, "checkout".toList)
          (93, "B".toList) (99, "valueFrom:".toList),
        .itemGap (13, "production".toList) (34, "checkout".toList)
          (182, "C".toList) (182, "C".toList),
        .itemGap (13, "production".toList) (34, "checkout".toList)
          (194, "D".toList) (200, "service:".toList),
        .itemGap (13, "production".toList) (34, "checkout".toList)
          (241, "E".toList) (247, "service:".toList),
        .itemGap (13, "production".toList) (34, "checkout".toList)
          (274, "F".toList) (280, "service:".toList),
        .binding (13, "production".toList) (34, "checkout".toList)
          (315, "G".toList) (330, "south".toList)] rfl ?_,
    exact_of_entries (g := entryGaps)
      [.entryGap (13, "production".toList) (34, "checkout".toList)
          (43, "replicas:".toList),
        .entryGap (13, "production".toList) (34, "checkout".toList)
          (55, "ports:".toList)] rfl ?_,
    exact_of_entries (g := programAndEnv)
      [.entryGap (13, "production".toList) (34, "checkout".toList)
          (43, "program:".toList),
        .entryGap (13, "production".toList) (34, "checkout".toList)
          (67, "env:".toList)] rfl ?_,
    exact_of_entries (g := openQuote)
      [.entryGap (13, "production".toList) (34, "checkout".toList)
          (43, "env:".toList)] rfl ?_,
    exact_of_entries (g := keyNamedAgain)
      [.entryGap (13, "production".toList) (34, "checkout".toList)
          (43, "env:".toList)] rfl ?_,
    exact_of_entries (g := keyGoesOn)
      [.entryGap (13, "production".toList) (34, "checkout".toList)
          (43, "env:".toList)] rfl ?_,
    exact_of_entries (g := quotesInPairs)
      [.entryGap (13, "production".toList) (34, "checkout".toList)
          (43, "env:".toList)] rfl ?_,
    exact_of_entries (g := aliasAsKey)
      [.entryGap (13, "production".toList) (34, "checkout".toList)
          (43, "env:".toList)] rfl ?_,
    exact_of_entries (g := noItems)
      [.entryGap (13, "production".toList) (34, "checkout".toList)
          (43, "env:".toList)] rfl ?_,
    exact_of_entries (g := workloadGoesOn)
      [.fileGap (0, "environment".toList)] rfl ?_,
    exact_of_entries (g := secondDocument)
      [.fileGap (0, "environment".toList)] rfl ?_,
    exact_of_entries (g := onlyTheHead)
      [.fileGap (0, "environment".toList)] rfl ?_,
    exact_of_entries (g := otherOrder)
      [.fileGap (19, "environment".toList)] rfl ?_,
    exact_of_entries (g := quotedKeys)
      [.fileGap (1, "environment".toList)] rfl ?_,
    exact_of_entries (g := flowStyle)
      [.fileGap (1, "environment".toList)] rfl ?_,
    exact_of_entries (g := notText)
      [.fileGap (0, "environment".toList)] rfl ?_,
    exact_of_entries (g := template)
      [.fileGap (0, "environment".toList)] rfl ?_,
    exact_of_entries (g := onlyATab)
      [.fileGap (0, "environment".toList)] rfl ?_,
    exact_of_entries (g := crlfLines)
      [.fileGap (0, "environment".toList)] rfl ?_,
    exact_of_entries (g := hiddenLineEnd)
      [.fileGap (0, "environment".toList)] rfl ?_,
    exact_of_entries (g := prose)
      [.fileGap (17, "environment".toList)] rfl ?_,
    exact_of_entries (g := otherWords) [] rfl ?_,
    exact_of_entries (g := unrelated) [] rfl ?_,
    fun _ h => absurd h List.not_mem_nil⟩
  -- Expose the source as characters before kernel reduction, which decodes its UTF-8 once.
  all_goals
    simp only [
      runsProgram, twoBindings, sameKeyTwice, bytesNotCharacters, itemGaps, entryGaps,
      programAndEnv, openQuote, keyNamedAgain, keyGoesOn, quotesInPairs, aliasAsKey, noItems,
      workloadGoesOn, secondDocument, onlyTheHead, otherOrder, quotedKeys, flowStyle, notText,
      template, onlyATab, crlfLines, hiddenLineEnd, prose, otherWords, unrelated]
    repeat rw [String.toList_ofList]
    decide +kernel

/-- Two occurrences in one golden file that take the field `n` from two places. -/
theorem grouped_of_starts {t : Mitos.ObsType} {sh : Mitos.Shape} {n : String} {g : Mitos.GoldenFile}
    {a b : Mitos.Observation} (hg : g ∈ model.examples.golden) (ha : a ∈ g.observations)
    (hb : b ∈ g.observations) (hat : a.type = t.name) (hbt : b.type = t.name)
    (han : a.names = sh.fields) (hbn : b.names = sh.fields)
    (h : (a.field? n).map (·.span.start) ≠ (b.field? n).map (·.span.start)) :
    Mitos.Grouped model model.examples t sh n :=
  .inl ⟨g, hg, a, ha, b, hb, fun e => h (by rw [e]), hat, hbt, han, hbn, .inl fun e => h (by
    simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map (·.start)) e)⟩

/-- Two occurrences in one golden file, for a field that all entries of a file share. -/
theorem grouped_of_shared {t : Mitos.ObsType} {sh : Mitos.Shape} {n : String} {g : Mitos.GoldenFile}
    {a b : Mitos.Observation} (hn : n = "environment" ∨ n = "workload")
    (hg : g ∈ model.examples.golden) (ha : a ∈ g.observations) (hb : b ∈ g.observations)
    (hat : a.type = t.name) (hbt : b.type = t.name) (han : a.names = sh.fields)
    (hbn : b.names = sh.fields)
    (h : (a.field? t.site).map (·.span.start) ≠ (b.field? t.site).map (·.span.start)) :
    Mitos.Grouped model model.examples t sh n := by
  refine .inl ⟨g, hg, a, ha, b, hb, fun e => h (by rw [e]), hat, hbt, han, hbn, .inr ?_⟩
  rintro s _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ - - - -
  rcases hn with rfl | rfl
  · exact (read_shares hx hy).1
  · exact (read_shares hx hy).2

/-- A file has at most one program. -/
theorem workload_once {s : String} {a b : Mitos.Observation} (ha : model.Holds s a)
    (hb : model.Holds s b) (hat : a.type = "deploy.workload") (hbt : b.type = "deploy.workload") :
    a = b := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  cases x <;> simp [Entry.observation] at hat
  cases y <;> simp [Entry.observation] at hbt
  obtain ⟨_, _, _, hl, he, hw, hp⟩ := workload_lines hx
  obtain ⟨_, _, _, hl', he', hw', hp'⟩ := workload_lines hy
  cases hl.symm.trans hl'
  cases he.symm.trans he'
  cases hw.symm.trans hw'
  cases hp.symm.trans hp'
  rfl

theorem model.adequate : model.Adequate model.examples where
  typesOk := by decide
  exact := exact
  meant := by
    simp only [model.examples, List.forall_mem_cons,
      runsProgram, twoBindings, sameKeyTwice, bytesNotCharacters, itemGaps, entryGaps,
      programAndEnv, openQuote, keyNamedAgain, keyGoesOn, quotesInPairs, aliasAsKey, noItems,
      workloadGoesOn, secondDocument, onlyTheHead, otherOrder, quotedKeys, flowStyle, notText,
      template, onlyATab, crlfLines, hiddenLineEnd, prose, otherWords, unrelated,
      List.not_mem_nil, false_implies, implies_true, and_true]
    decide
  read := by
    intro g hg o ho
    obtain ⟨e, he, rfl⟩ := (exact g hg o).2 ho
    exact read_fields he
  conforms := by
    rintro s o ⟨e, -, rfl⟩
    exact conforms e
  siteUnique := by
    rintro s a b ⟨e, he, rfl⟩ ⟨e', he', rfl⟩ - h
    simp only [model, site_observation, Option.map_some, Option.some.injEq] at h
    rw [read_unique he he' h]
  shown := by
    intro t ht sh hsh
    simp only [model, types, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
    · cases hsh
      exact ⟨runsProgram, by simp [model.examples], _, .head _, rfl, rfl⟩
    · cases hsh
      exact ⟨twoBindings, by simp [model.examples], _, .head _, rfl, rfl⟩
    · rcases hsh with rfl | rfl | rfl
      · exact ⟨itemGaps, by simp [model.examples], _, .head _, rfl, rfl⟩
      · exact ⟨entryGaps, by simp [model.examples], _, .head _, rfl, rfl⟩
      · exact ⟨quotedKeys, by simp [model.examples], _, .head _, rfl, rfl⟩
  grouped := by
    intro t ht sh hsh n hn hne
    simp only [model, types, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
    · exact .inr fun s a b ha hb hat hbt => workload_once ha hb hat hbt
    · cases hsh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      have hg : twoBindings ∈ model.examples.golden := by simp [model.examples]
      rcases hn with rfl | rfl | rfl | rfl
      · exact grouped_of_shared (.inl rfl) hg (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
          (by decide : some 58 ≠ some 99)
      · exact grouped_of_shared (.inr rfl) hg (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
          (by decide : some 58 ≠ some 99)
      · exact absurd rfl hne
      · exact grouped_of_starts hg (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
          (by decide : some 83 ≠ some 123)
    · have hi : itemGaps ∈ model.examples.golden := by simp [model.examples]
      have he : entryGaps ∈ model.examples.golden := by simp [model.examples]
      rcases hsh with rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      · rcases hn with rfl | rfl | rfl | rfl
        · exact grouped_of_shared (.inl rfl) hi (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
            (by decide : some 64 ≠ some 99)
        · exact grouped_of_shared (.inr rfl) hi (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
            (by decide : some 64 ≠ some 99)
        · exact grouped_of_starts hi (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
            (by decide : some 58 ≠ some 93)
        · exact absurd rfl hne
      · rcases hn with rfl | rfl | rfl
        · exact grouped_of_shared (.inl rfl) he (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
            (by decide : some 43 ≠ some 55)
        · exact grouped_of_shared (.inr rfl) he (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
            (by decide : some 43 ≠ some 55)
        · exact absurd rfl hne
      · exact absurd hn hne
  told_apart := ⟨runsProgram, by simp [model.examples], unrelated, by simp [model.examples], _,
    .head _, fun _ h => absurd h List.not_mem_nil⟩

end Models.DeployBinding
