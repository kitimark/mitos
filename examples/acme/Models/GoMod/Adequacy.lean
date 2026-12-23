module

public import Mitos.Core
public import Models.GoMod
public import Models.GoMod.Examples

@[expose] public section

/-!
# Adequacy of the `go.mod` model

The entries of each golden file and its golden observations reduce definitionally to one list of
stretches, so nothing compares `String`s in the kernel.
-/

namespace Models.GoMod

theorem exact_of_entries {g : Mitos.GoldenFile} (es : List Entry) (hr : entries g.file = es)
    (hf : g.observations = es.map Entry.observation) :
    ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  intro o
  rw [hf, ← hr]
  rfl

theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  simp only [model.examples, List.forall_mem_cons]
  exact ⟨
    exact_of_entries (g := wholeFile)
      [.module (7, "example.com/app".toList),
        .requirement (44, "example.com/lib".toList) (60, "v1.2.0".toList),
        .requirement (69, "example.com/util".toList) (86, "v0.4.1".toList),
        .replacement (116, "example.com/lib".toList) (135, "../lib".toList)] rfl rfl,
    exact_of_entries (g := commentedOutLine) [] rfl rfl,
    exact_of_entries (g := excludeBlockIsNotRequired)
      [.requirement (11, "example.com/lib".toList) (27, "v1.2.0".toList)] rfl rfl,
    exact_of_entries (g := moduleBlock) [.module (10, "example.com/app".toList)] rfl rfl,
    exact_of_entries (g := quotedPath)
      [.requirement (9, "example.com/lib".toList) (26, "v1.2.0".toList),
        .requirement (41, "example.com/util".toList) (58, "\"v0.4.1\"".toList)] rfl rfl,
    exact_of_entries (g := wrongArgumentCount) [] rfl rfl,
    exact_of_entries (g := commentTouchingPath) [.module (7, "example.com/app".toList)] rfl rfl,
    exact_of_entries (g := carriageReturnIsNotInPath)
      [.module (7, "example.com/app".toList),
        .requirement (32, "example.com/lib".toList) (48, "v1.2.0".toList)] rfl rfl,
    exact_of_entries (g := parenTouchingVerb)
      [.requirement (10, "example.com/lib".toList) (26, "v1.2.0".toList)] rfl rfl,
    exact_of_entries (g := charOffsetNotByteOffset)
      [.requirement (17, "example.com/é".toList) (32, "v1.2.0".toList)] rfl rfl,
    exact_of_entries (g := lonePunctuationIsNotAPath) [] rfl rfl,
    exact_of_entries (g := quoteInsidePath) [] rfl rfl,
    exact_of_entries (g := quotedModulePath) [.module (8, "example.com/app".toList)] rfl rfl,
    exact_of_entries (g := quotesHoldOneToken)
      [.requirement (9, "example.com/my lib//(x)".toList) (34, "v1.2.0".toList)] rfl rfl,
    exact_of_entries (g := quoteTouchingVersion)
      [.requirement (9, "example.com/lib".toList) (25, "v1.2.0".toList)] rfl rfl,
    exact_of_entries (g := escapedPathIsNotRead) [] rfl rfl,
    exact_of_entries (g := escapedVersionIsRaw)
      [.requirement (8, "example.com/lib".toList) (24, "\"v1\\x2e2.0\"".toList)] rfl rfl,
    exact_of_entries (g := emptyQuotesAreNotAPath) [] rfl rfl,
    exact_of_entries (g := quotedVerbIsNotAVerb) [] rfl rfl,
    exact_of_entries (g := unclosedQuoteIsNotAPath) [] rfl rfl,
    exact_of_entries (g := quoteInsideWordOpensNoString) [] rfl rfl,
    exact_of_entries (g := backquotedPathIsNotRead) [] rfl rfl,
    exact_of_entries (g := doubleQuoteInsidePath) [] rfl rfl,
    exact_of_entries (g := singleQuotedPathIsNotRead) [] rfl rfl,
    exact_of_entries (g := replaceBlock)
      [.replacement (11, "a.b/c".toList) (27, "./c".toList),
        .replacement (32, "a.b/d".toList) (41, "x.y/d".toList),
        .replacement (55, "a.b/e".toList) (71, "x.y/e".toList)] rfl rfl,
    exact_of_entries (g := quotedReplace)
      [.replacement (9, "a.b/c".toList) (20, "../my lib".toList)] rfl rfl,
    exact_of_entries (g := malformedReplace) [] rfl rfl,
    exact_of_entries (g := arrowAsTarget)
      [.replacement (8, "a.b/c".toList) (17, "=>".toList)] rfl rfl,
    exact_of_entries (g := arrowOfAnotherVerb) [] rfl rfl,
    fun _ h => absurd h List.not_mem_nil⟩

theorem declares_meant (before path : String) : (declares before path).Meant types :=
  ⟨congrArg some (congrArg (Mitos.Identity.mk "go-module") (by simp)), rfl⟩

theorem requires_meant (before path between version : String) :
    (requires before path between version).Meant types :=
  ⟨congrArg some (congrArg (Mitos.Identity.mk "go-module") (by simp)), rfl⟩

theorem replaces_meant (before path between target : String) :
    (replaces before path between target).Meant types := ⟨rfl, rfl⟩

theorem replaceBlock_mem : replaceBlock ∈ model.examples.golden := by
  simp only [model.examples, List.mem_cons, true_or, or_true]

theorem model.adequate : model.Adequate model.examples where
  typesOk := by decide
  exact := exact
  meant := by
    simp only [model.examples, List.forall_mem_cons, wholeFile, commentedOutLine,
      excludeBlockIsNotRequired, moduleBlock, quotedPath, wrongArgumentCount, commentTouchingPath,
      carriageReturnIsNotInPath, parenTouchingVerb, charOffsetNotByteOffset,
      lonePunctuationIsNotAPath, quoteInsidePath, quotedModulePath, quotesHoldOneToken,
      quoteTouchingVersion, escapedPathIsNotRead, escapedVersionIsRaw, emptyQuotesAreNotAPath,
      quotedVerbIsNotAVerb, unclosedQuoteIsNotAPath, quoteInsideWordOpensNoString,
      backquotedPathIsNotRead, doubleQuoteInsidePath, singleQuotedPathIsNotRead,
      replaceBlock, quotedReplace, malformedReplace, arrowAsTarget, arrowOfAnotherVerb, model,
      declares_meant, requires_meant, replaces_meant, List.not_mem_nil, false_implies,
      implies_true, and_true]
  read := fun g hg o ho => observations_read ((exact g hg o).2 ho)
  conforms := by
    intro s o ho
    obtain ⟨entry, -, rfl⟩ := List.mem_map.1 ho
    exact conforms entry
  siteUnique := by
    intro s a b ha hb _ h
    obtain ⟨a, ha', rfl⟩ := List.mem_map.1 (show a ∈ observations s from ha)
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (show b ∈ observations s from hb)
    simp only [model, site_observation, Option.map_some, Option.some.injEq] at h
    rw [entries_unique ha' hb' h]
  shown := by
    intro t ht sh hsh
    simp only [model, types, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> cases List.mem_singleton.1 hsh
    · exact ⟨wholeFile, .head _, _, .head _, rfl, rfl⟩
    · exact ⟨wholeFile, .head _, _, .tail _ (.head _), rfl, rfl⟩
    · exact ⟨replaceBlock, replaceBlock_mem, _, .head _, rfl, rfl⟩
  grouped := by
    intro t ht sh hsh n hn hne
    simp only [model, types, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> cases List.mem_singleton.1 hsh
    · exact absurd (List.mem_singleton.1 hn) hne
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · exact absurd rfl hne
      · have spans : (60 : Nat) ≠ 86 := by decide
        refine .inl ⟨wholeFile, .head _, _, .tail _ (.head _), _, .tail _ (.tail _ (.head _)),
          fun h => ?_, rfl, rfl, rfl, rfl, .inl fun h => ?_⟩
        · exact spans (congrArg (fun o => ((o.field? "version").map (·.span.start)).getD 0) h)
        · exact spans (congrArg (fun s => (s.map (·.start)).getD 0) h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · exact absurd rfl hne
      · have spans : (27 : Nat) ≠ 41 := by decide
        refine .inl ⟨replaceBlock, replaceBlock_mem, _, .head _, _, .tail _ (.head _),
          fun h => ?_, rfl, rfl, rfl, rfl, .inl fun h => ?_⟩
        · exact spans (congrArg (fun o => ((o.field? "target").map (·.span.start)).getD 0) h)
        · exact spans (congrArg (fun s => (s.map (·.start)).getD 0) h)
  told_apart := ⟨wholeFile, .head _, commentedOutLine, .tail _ (.head _), _, .head _,
    fun _ h => absurd h List.not_mem_nil⟩

end Models.GoMod
