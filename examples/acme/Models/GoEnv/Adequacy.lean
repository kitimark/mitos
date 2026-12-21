module

public import Mitos.Core
public import Models.GoEnv
public import Models.GoEnv.Examples

@[expose] public section

namespace Models.GoEnv

open Models.GoLex

-- Check both directions together so kernel reduction can share the token stream.
theorem golden_of_paired {g : Mitos.GoldenFile} (es : List Entry)
    (hf : g.facts = es.map fact)
    (both : (∀ m < (tokens g.file.toList).length, EnvCall (tokens g.file.toList) m →
      ((tokens g.file.toList)[m + 2]?.bind Token.path?).all (fun e => decide (e ∈ es)) = true)
    ∧ (∀ e ∈ es, ∃ m < (tokens g.file.toList).length,
      EnvCall (tokens g.file.toList) m ∧
        (tokens g.file.toList)[m + 2]?.bind Token.path? = some e)) :
    (∀ f, model.Holds g.file f ↔ f ∈ g.facts) ∧
    (∀ f ∈ g.facts, f.span.text g.file.toList = some f.ident.key.toList) := by
  exact golden_of_entries es hf both.1 both.2

set_option maxHeartbeats 1600000 in
theorem model.adequate : model.Adequate model.examples := by
  have all : ∀ g ∈ model.examples.golden,
      (∀ f, model.Holds g.file f ↔ f ∈ g.facts) ∧
      (∀ f ∈ g.facts, f.span.text g.file.toList = some f.ident.key.toList) := by
    simp only [model.examples, List.forall_mem_cons]
    refine ⟨
      golden_of_paired (g := singleGetenv) [(56, "HOME".toList)] ?_ ?_,
      golden_of_paired (g := lookupEnv) [(65, "PATH".toList)] ?_ ?_,
      golden_of_paired (g := importGroupAndAlias) [(60, "A".toList)] ?_ ?_,
      golden_of_paired (g := dotImport) [(42, "A".toList), (87, "C".toList)] ?_ ?_,
      golden_of_paired (g := noOsImport) [] ?_ ?_,
      golden_of_paired (g := blankImport) [] ?_ ?_,
      golden_of_paired (g := commentOrString) [(134, "E".toList)] ?_ ?_,
      golden_of_paired (g := argumentIsNotOneLiteral) [(167, "F".toList)] ?_ ?_,
      golden_of_paired (g := escapedKeyIsNotRead) [(70, "RAW\\X".toList), (97, "PLAIN".toList)] ?_ ?_,
      golden_of_paired (g := carriageReturnRawKeyIsNotRead) [(68, "C".toList)] ?_ ?_,
      golden_of_paired (g := otherFunctionsAreNotReads) [(191, "G".toList)] ?_ ?_,
      golden_of_paired (g := qualifiedNameIsNotOs) [(117, "D".toList)] ?_ ?_,
      golden_of_paired (g := nonAsciiKeyAndOffset) [(44, "É".toList), (72, "ÜBER".toList)] ?_ ?_,
      golden_of_paired (g := crlfLines) [(47, "A".toList), (71, "B".toList)] ?_ ?_,
      golden_of_paired (g := commentsInsideCall) [(62, "A".toList), (117, "B".toList)] ?_ ?_,
      golden_of_paired (g := twoNamesForOs) [(56, "A".toList), (78, "B".toList)] ?_ ?_,
      golden_of_paired (g := emptyKeyIsNotRead) [(65, "B".toList)] ?_ ?_,
      golden_of_paired (g := importInGroupAfterOthers) [(81, "V".toList)] ?_ ?_,
      golden_of_paired (g := noReads) [] ?_ ?_,
      fun _ h => absurd h List.not_mem_nil⟩
    -- Rewrite the source and span prefixes with String.toList_ofList before kernel reduction.
    -- Otherwise each proof decodes the same long UTF-8 literals byte by byte.
    all_goals
      simp only [singleGetenv, lookupEnv, importGroupAndAlias, dotImport, noOsImport, blankImport,
        commentOrString, argumentIsNotOneLiteral, escapedKeyIsNotRead, carriageReturnRawKeyIsNotRead,
        otherFunctionsAreNotReads, qualifiedNameIsNotOs, nonAsciiKeyAndOffset, crlfLines,
        commentsInsideCall, twoNamesForOs, emptyKeyIsNotRead, importInGroupAfterOthers, noReads]
    all_goals
      -- For the facts, simplify the literal string equalities before computing spans.
      try
        unfold fact
        simp <;> unfold Mitos.Span.after
    all_goals
      repeat rw [String.toList_ofList]
      decide +kernel
  exact ⟨fun g hg => (all g hg).1, fun g hg => (all g hg).2,
    fun _ _ ⟨_, _, hf⟩ => hf ▸ .head _, singleGetenv, (.head _),
    noReads, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))), _, .head _, fun _ h => absurd h List.not_mem_nil⟩

end Models.GoEnv
