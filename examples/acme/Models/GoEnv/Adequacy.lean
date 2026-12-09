module

public import Mitos.Core
public import Models.GoEnv
public import Models.GoEnv.Examples

@[expose] public section

namespace Models.GoEnv

set_option maxHeartbeats 1600000 in
theorem model.adequate : model.Adequate model.examples := by
  have h1 := golden_of_entries (g := singleGetenv)
    [(56, "HOME".toList)]
    (by simp [singleGetenv, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := golden_of_entries (g := lookupEnv)
    [(65, "PATH".toList)]
    (by simp [lookupEnv, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 := golden_of_entries (g := importGroupAndAlias)
    [(60, "A".toList)]
    (by simp [importGroupAndAlias, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h4 := golden_of_entries (g := dotImport)
    [(42, "A".toList), (87, "C".toList)]
    (by simp [dotImport, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h5 := golden_of_entries (g := noOsImport)
    []
    rfl (by decide +kernel) (by decide +kernel)
  have h6 := golden_of_entries (g := blankImport)
    []
    rfl (by decide +kernel) (by decide +kernel)
  have h7 := golden_of_entries (g := commentOrString)
    [(134, "E".toList)]
    (by simp [commentOrString, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h8 := golden_of_entries (g := argumentIsNotOneLiteral)
    [(167, "F".toList)]
    (by simp [argumentIsNotOneLiteral, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h9 := golden_of_entries (g := escapedKeyIsNotRead)
    [(70, "RAW\\X".toList), (97, "PLAIN".toList)]
    (by simp [escapedKeyIsNotRead, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h10 := golden_of_entries (g := carriageReturnRawKeyIsNotRead)
    [(68, "C".toList)]
    (by simp [carriageReturnRawKeyIsNotRead, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h11 := golden_of_entries (g := otherFunctionsAreNotReads)
    [(191, "G".toList)]
    (by simp [otherFunctionsAreNotReads, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h12 := golden_of_entries (g := qualifiedNameIsNotOs)
    [(117, "D".toList)]
    (by simp [qualifiedNameIsNotOs, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h13 := golden_of_entries (g := nonAsciiKeyAndOffset)
    [(44, "É".toList), (72, "ÜBER".toList)]
    (by simp [nonAsciiKeyAndOffset, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h14 := golden_of_entries (g := crlfLines)
    [(47, "A".toList), (71, "B".toList)]
    (by simp [crlfLines, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h15 := golden_of_entries (g := commentsInsideCall)
    [(62, "A".toList), (117, "B".toList)]
    (by simp [commentsInsideCall, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h16 := golden_of_entries (g := twoNamesForOs)
    [(56, "A".toList), (78, "B".toList)]
    (by simp [twoNamesForOs, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h17 := golden_of_entries (g := emptyKeyIsNotRead)
    [(65, "B".toList)]
    (by simp [emptyKeyIsNotRead, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h18 := golden_of_entries (g := importInGroupAfterOthers)
    [(81, "V".toList)]
    (by simp [importInGroupAfterOthers, fact] <;> decide +kernel) (by decide +kernel) (by decide +kernel)
  have h19 := golden_of_entries (g := noReads)
    []
    rfl (by decide +kernel) (by decide +kernel)
  have all : ∀ g ∈ model.examples.golden,
      (∀ f, model.Holds g.file f ↔ f ∈ g.facts) ∧
      (∀ f ∈ g.facts, f.span.text g.file.toList = some f.ident.key.toList) := by
    intro g hg
    simp only [model.examples, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  exact ⟨fun g hg => (all g hg).1, fun g hg => (all g hg).2, singleGetenv, (.head _),
    noReads, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))), _, .head _, fun _ h => absurd h List.not_mem_nil⟩

end Models.GoEnv
