module

public import Mitos.Core
public import Models.GoEnv
public import Models.GoEnv.Examples

@[expose] public section

namespace Models.GoEnv

open Models.GoLex

set_option maxHeartbeats 1600000 in
theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  simp only [model.examples, List.forall_mem_cons]
  refine ⟨
    exact_of_keys (g := singleGetenv) [(56, "HOME".toList)] rfl ?_,
    exact_of_keys (g := lookupEnv) [(65, "PATH".toList)] rfl ?_,
    exact_of_keys (g := importGroupAndAlias) [(60, "A".toList)] rfl ?_,
    exact_of_keys (g := dotImport) [(42, "A".toList), (87, "C".toList)] rfl ?_,
    exact_of_keys (g := noOsImport) [] rfl ?_,
    exact_of_keys (g := blankImport) [] rfl ?_,
    exact_of_keys (g := commentOrString) [(134, "E".toList)] rfl ?_,
    exact_of_keys (g := argumentIsNotOneLiteral) [(167, "F".toList)] rfl ?_,
    exact_of_keys (g := escapedKeyIsNotRead) [(70, "RAW\\X".toList), (97, "PLAIN".toList)] rfl ?_,
    exact_of_keys (g := carriageReturnRawKeyIsNotRead) [(68, "C".toList)] rfl ?_,
    exact_of_keys (g := otherFunctionsAreNotReads) [(191, "G".toList)] rfl ?_,
    exact_of_keys (g := qualifiedNameIsNotOs) [(117, "D".toList)] rfl ?_,
    exact_of_keys (g := nonAsciiKeyAndOffset) [(44, "É".toList), (72, "ÜBER".toList)] rfl ?_,
    exact_of_keys (g := crlfLines) [(47, "A".toList), (71, "B".toList)] rfl ?_,
    exact_of_keys (g := commentsInsideCall) [(62, "A".toList), (117, "B".toList)] rfl ?_,
    exact_of_keys (g := twoNamesForOs) [(56, "A".toList), (78, "B".toList)] rfl ?_,
    exact_of_keys (g := emptyKeyIsNotRead) [(65, "B".toList)] rfl ?_,
    exact_of_keys (g := importInGroupAfterOthers) [(81, "V".toList)] rfl ?_,
    exact_of_keys (g := noReads) [] rfl ?_,
    fun _ h => absurd h List.not_mem_nil⟩
  -- Expose the source as characters before kernel reduction, which decodes its UTF-8 once.
  all_goals
    simp only [singleGetenv, lookupEnv, importGroupAndAlias, dotImport, noOsImport, blankImport,
      commentOrString, argumentIsNotOneLiteral, escapedKeyIsNotRead, carriageReturnRawKeyIsNotRead,
      otherFunctionsAreNotReads, qualifiedNameIsNotOs, nonAsciiKeyAndOffset, crlfLines,
      commentsInsideCall, twoNamesForOs, emptyKeyIsNotRead, importInGroupAfterOthers, noReads]
    repeat rw [String.toList_ofList]
    decide +kernel

theorem reads_meant (before key : String) : (reads before key).Meant types :=
  ⟨congrArg some (congrArg (Mitos.Identity.mk "env") (by simp)), rfl⟩

theorem model.adequate : model.Adequate model.examples where
  typesOk := by decide
  exact := exact
  meant := by
    simp only [model.examples, List.forall_mem_cons, singleGetenv, lookupEnv, importGroupAndAlias,
      dotImport, noOsImport, blankImport, commentOrString, argumentIsNotOneLiteral,
      escapedKeyIsNotRead, carriageReturnRawKeyIsNotRead, otherFunctionsAreNotReads,
      qualifiedNameIsNotOs, nonAsciiKeyAndOffset, crlfLines, commentsInsideCall, twoNamesForOs,
      emptyKeyIsNotRead, importInGroupAfterOthers, noReads, model, reads_meant, List.not_mem_nil,
      false_implies, implies_true, and_true]
  read := by
    intro g hg o ho
    obtain ⟨key, h, rfl⟩ := (exact g hg o).2 ho
    exact reads_read h
  conforms := by
    rintro s o ⟨key, -, rfl⟩
    exact conforms key
  siteUnique := by
    rintro s a b ⟨k, hk, rfl⟩ ⟨k', hk', rfl⟩ - h
    simp only [model, site_observation, Option.map_some, Option.some.injEq] at h
    rw [reads_unique hk hk' h]
  shown := by
    intro t ht sh hsh
    cases List.mem_singleton.1 ht
    cases List.mem_singleton.1 hsh
    exact ⟨singleGetenv, .head _, _, .head _, rfl, rfl⟩
  grouped := by
    intro t ht sh hsh n hn hne
    cases List.mem_singleton.1 ht
    cases List.mem_singleton.1 hsh
    exact absurd (List.mem_singleton.1 hn) hne
  told_apart := ⟨singleGetenv, .head _, noReads, by simp only [model.examples, List.mem_cons,
    true_or, or_true], _, .head _, fun _ h => absurd h List.not_mem_nil⟩

end Models.GoEnv
