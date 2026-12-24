module

public import Mitos.Core
public import Models.GoGrpcClient
public import Models.GoGrpcClient.Examples

@[expose] public section

namespace Models.GoGrpcClient

open Models.GoLex

set_option maxRecDepth 4000 in
theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  simp only [model.examples, List.forall_mem_cons]
  refine ⟨
    exact_of_entries (g := twoClients)
      [.call (some ((23, "a".toList), (48, "a".toList))) (28, "q".toList) (30, "NewAClient".toList)
          (50, "Get".toList),
        .call (some ((23, "a".toList), (60, "a".toList))) (28, "q".toList) (30, "NewAClient".toList)
          (62, "Put".toList),
        .call (some ((72, "b".toList), (97, "b".toList))) (77, "r".toList) (79, "NewBClient".toList)
          (99, "Get".toList)] rfl ?_,
    exact_of_entries (g := chained)
      [.call none (23, "q".toList) (25, "NewAClient".toList) (42, "Get".toList),
        .call none (52, "r".toList) (54, "NewBClient".toList) (71, "Put".toList)] rfl ?_,
    exact_of_entries (g := rawCalls)
      [.raw (some (23, "conn".toList)) (28, "Invoke".toList),
        .raw (some (67, "cc".toList)) (70, "NewStream".toList),
        .raw none (115, "Invoke".toList)] rfl ?_,
    exact_of_entries (g := notRaw) [] rfl ?_,
    exact_of_entries (g := imports)
      [.call none (51, "q".toList) (53, "NewAClient".toList) (70, "Get".toList),
        .call none (80, "r".toList) (82, "NewBClient".toList) (99, "Get".toList)] rfl ?_,
    exact_of_entries (g := notCalled)
      [.gap (31, "NewAClient".toList),
        .gap (57, "NewBClient".toList),
        .gap (83, "NewCClient".toList),
        .gap (110, "NewDClient".toList)] rfl ?_,
    exact_of_entries (g := alsoPassedOn)
      [.gap (30, "NewAClient".toList),
        .call (some ((23, "a".toList), (48, "a".toList))) (28, "q".toList) (30, "NewAClient".toList)
          (50, "Get".toList)] rfl ?_,
    exact_of_entries (g := methodValue)
      [.gap (30, "NewAClient".toList),
        .call (some ((23, "a".toList), (48, "a".toList))) (28, "q".toList) (30, "NewAClient".toList)
          (50, "Get".toList)] rfl ?_,
    exact_of_entries (g := setAgain)
      [.gap (30, "NewAClient".toList)] rfl ?_,
    exact_of_entries (g := setInParentheses)
      [.gap (30, "NewAClient".toList)] rfl ?_,
    exact_of_entries (g := setInList)
      [.gap (30, "NewAClient".toList)] rfl ?_,
    exact_of_entries (g := addressTaken)
      [.gap (30, "NewAClient".toList)] rfl ?_,
    exact_of_entries (g := declaredAgain)
      [.gap (30, "NewAClient".toList)] rfl ?_,
    exact_of_entries (g := parameter)
      [.gap (30, "NewAClient".toList)] rfl ?_,
    exact_of_entries (g := inClosure)
      [.call (some ((23, "a".toList), (60, "a".toList))) (28, "q".toList) (30, "NewAClient".toList)
          (62, "Get".toList)] rfl ?_,
    exact_of_entries (g := inHeader)
      [.gap (33, "NewAClient".toList)] rfl ?_,
    exact_of_entries (g := inFor)
      [.gap (34, "NewAClient".toList)] rfl ?_,
    exact_of_entries (g := inSwitch)
      [.gap (37, "NewAClient".toList)] rfl ?_,
    exact_of_entries (g := twoVariables)
      [.gap (40, "NewAClient".toList)] rfl ?_,
    exact_of_entries (g := secondVariable)
      [.gap (33, "NewAClient".toList)] rfl ?_,
    exact_of_entries (g := otherClause)
      [.call (some ((43, "a".toList), (69, "a".toList))) (48, "q".toList) (50, "NewAClient".toList)
          (71, "Get".toList)] rfl ?_,
    exact_of_entries (g := otherBlock)
      [.gap (34, "NewAClient".toList)] rfl ?_,
    exact_of_entries (g := shadowedPackage)
      [.gap (28, "NewAClient".toList)] rfl ?_,
    exact_of_entries (g := fieldOfPackageName)
      [.gap (27, "NewAClient".toList)] rfl ?_,
    exact_of_entries (g := ownPackage)
      [.gap (28, "NewAClient".toList)] rfl ?_,
    exact_of_entries (g := constructorValue)
      [.gap (30, "NewAClient".toList)] rfl ?_,
    exact_of_entries (g := resultOfMethod)
      [.call none (28, "q".toList) (30, "NewAClient".toList) (47, "Inner".toList)] rfl ?_,
    exact_of_entries (g := otherSelectors)
      [.gap (30, "NewAClient".toList)] rfl ?_,
    exact_of_entries (g := oneArgument)
      [.call none (23, "q".toList) (25, "NewAClient".toList) (54, "Get".toList)] rfl ?_,
    exact_of_entries (g := otherConstructors) [] rfl ?_,
    exact_of_entries (g := declarations) [] rfl ?_,
    exact_of_entries (g := hidden)
      [.call none (86, "q".toList) (88, "NewAClient".toList) (118, "Get".toList)] rfl ?_,
    exact_of_entries (g := lineEnds)
      [.gap (30, "NewAClient".toList),
        .gap (63, "NewBClient".toList)] rfl ?_,
    exact_of_entries (g := spaced)
      [.gap (25, "NewAClient".toList),
        .gap (53, "NewBClient".toList),
        .gap (74, "NewCClient".toList)] rfl ?_,
    exact_of_entries (g := inHeaders)
      [.gap (30, "NewAClient".toList),
        .gap (100, "NewBClient".toList),
        .gap (161, "NewCClient".toList),
        .gap (229, "NewDClient".toList)] rfl ?_,
    exact_of_entries (g := otherParameters)
      [.gap (30, "NewAClient".toList),
        .gap (87, "NewBClient".toList)] rfl ?_,
    exact_of_entries (g := variadicPackage)
      [.gap (31, "NewAClient".toList)] rfl ?_,
    exact_of_entries (g := comparedLast)
      [.gap (30, "NewAClient".toList),
        .call (some ((23, "a".toList), (74, "a".toList))) (28, "q".toList) (30, "NewAClient".toList)
          (76, "Get".toList)] rfl ?_,
    exact_of_entries (g := afterFuncType)
      [.gap (37, "NewAClient".toList)] rfl ?_,
    exact_of_entries (g := usedBefore)
      [.call (some ((42, "a".toList), (68, "a".toList))) (47, "q".toList) (49, "NewAClient".toList)
          (70, "Put".toList)] rfl ?_,
    exact_of_entries (g := otherQualifiers)
      [.gap (27, "NewAClient".toList),
        .gap (66, "NewBClient".toList)] rfl ?_,
    exact_of_entries (g := ownValue) [] rfl ?_,
    exact_of_entries (g := indexArgument)
      [.gap (30, "NewAClient".toList),
        .call (some ((23, "a".toList), (54, "a".toList))) (28, "q".toList) (30, "NewAClient".toList)
          (56, "Get".toList)] rfl ?_,
    exact_of_entries (g := innerSwitch)
      [.call (some ((23, "a".toList), (68, "a".toList))) (28, "q".toList) (30, "NewAClient".toList)
          (70, "Get".toList)] rfl ?_,
    exact_of_entries (g := defaultClause)
      [.call (some ((43, "a".toList), (69, "a".toList))) (48, "q".toList) (50, "NewAClient".toList)
          (71, "Get".toList)] rfl ?_,
    exact_of_entries (g := constBefore)
      [.gap (53, "NewAClient".toList),
        .call (some ((46, "a".toList), (71, "a".toList))) (51, "q".toList) (53, "NewAClient".toList)
          (73, "Get".toList)] rfl ?_,
    exact_of_entries (g := sameField)
      [.call (some ((23, "a".toList), (48, "a".toList))) (28, "q".toList) (30, "NewAClient".toList)
          (50, "Get".toList)] rfl ?_,
    exact_of_entries (g := bracketsAfterSemicolon)
      [.gap (30, "NewAClient".toList)] rfl ?_,
    exact_of_entries (g := nextCall)
      [.gap (30, "NewAClient".toList),
        .call (some ((23, "a".toList), (48, "a".toList))) (28, "q".toList) (30, "NewAClient".toList)
          (50, "Get".toList)] rfl ?_,
    exact_of_entries (g := otherMethods) [] rfl ?_,
    exact_of_entries (g := spacedDeclaration) [] rfl ?_,
    fun _ h => absurd h List.not_mem_nil⟩
  -- Expose the source as characters before kernel reduction, which decodes its UTF-8 once.
  all_goals
    simp only [twoClients, chained, rawCalls, notRaw, imports, notCalled, alsoPassedOn, methodValue,
      setAgain, setInParentheses, setInList, addressTaken, declaredAgain, parameter, inClosure,
      inHeader, inFor, inSwitch, twoVariables, secondVariable, otherClause, otherBlock,
      shadowedPackage, fieldOfPackageName, ownPackage, constructorValue, resultOfMethod,
      otherSelectors, oneArgument, otherConstructors, declarations, hidden, lineEnds, spaced,
      inHeaders, otherParameters, variadicPackage, comparedLast, afterFuncType, usedBefore,
      otherQualifiers, ownValue, indexArgument, innerSwitch, defaultClause, constBefore, sameField,
      bracketsAfterSemicolon, nextCall, otherMethods, spacedDeclaration]
    repeat rw [String.toList_ofList]
    decide +kernel

theorem calls_meant (a b c d e : Place) : (calls a b c d e).Meant model.types := ⟨rfl, rfl⟩

theorem chains_meant (a b c : Place) : (chains a b c).Meant model.types := ⟨rfl, rfl⟩

theorem raws_meant (a b : Place) : (raws a b).Meant model.types := ⟨rfl, rfl⟩

theorem raw_meant (a : Place) : (raw a).Meant model.types := ⟨rfl, rfl⟩

theorem missed_meant (a : Place) : (missed a).Meant model.types := ⟨rfl, rfl⟩

/-- Two occurrences in one golden file that take the field `n` from two places. -/
theorem grouped_of_starts {t : Mitos.ObsType} {sh : Mitos.Shape} {n : String} {g : Mitos.GoldenFile}
    {a b : Mitos.Observation} (hg : g ∈ model.examples.golden) (ha : a ∈ g.observations)
    (hb : b ∈ g.observations) (hat : a.type = t.name) (hbt : b.type = t.name)
    (han : a.names = sh.fields) (hbn : b.names = sh.fields)
    (h : (a.field? n).map (·.span.start) ≠ (b.field? n).map (·.span.start)) :
    Mitos.Grouped model model.examples t sh n :=
  .inl ⟨g, hg, a, ha, b, hb, fun e => h (by rw [e]), hat, hbt, han, hbn, .inl fun e => h (by
    simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map (·.start)) e)⟩

set_option maxRecDepth 4000 in
theorem model.adequate : model.Adequate model.examples where
  typesOk := by decide
  exact := exact
  meant := by
    simp only [model.examples, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => absurd h List.not_mem_nil⟩
    all_goals
      simp only [twoClients, chained, rawCalls, notRaw, imports, notCalled, alsoPassedOn,
        methodValue, setAgain, setInParentheses, setInList, addressTaken, declaredAgain, parameter,
        inClosure, inHeader, inFor, inSwitch, twoVariables, secondVariable, otherClause, otherBlock,
        shadowedPackage, fieldOfPackageName, ownPackage, constructorValue, resultOfMethod,
        otherSelectors, oneArgument, otherConstructors, declarations, hidden, lineEnds, spaced,
        inHeaders, otherParameters, variadicPackage, comparedLast, afterFuncType, usedBefore,
        otherQualifiers, ownValue, indexArgument, innerSwitch, defaultClause, constBefore,
        sameField, bracketsAfterSemicolon, nextCall, otherMethods, spacedDeclaration,
        List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, calls_meant,
        chains_meant, raws_meant, raw_meant, missed_meant]
  read := by
    intro g hg o ho
    obtain ⟨e, he, rfl⟩ := (exact g hg o).2 ho
    exact states_read he
  conforms := by
    rintro s o ⟨e, -, rfl⟩
    exact conforms e
  siteUnique := by
    rintro s a b ⟨e, he, rfl⟩ ⟨e', he', rfl⟩ ht h
    simp only [model, site_observation, Option.map_some, Option.some.injEq] at h
    rw [states_unique he he' ht h]
  shown := by
    intro t ht sh hsh
    simp only [model, types, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
    · rcases hsh with rfl | rfl
      · exact ⟨twoClients, .head _, _, .head _, rfl, rfl⟩
      · exact ⟨chained, .tail _ (.head _), _, .head _, rfl, rfl⟩
    · cases hsh
      exact ⟨notCalled, by simp only [model.examples, List.mem_cons, true_or, or_true],
          _, .head _, rfl, rfl⟩
    · rcases hsh with rfl | rfl
      · exact ⟨rawCalls, by simp only [model.examples, List.mem_cons, true_or, or_true],
          _, .head _, rfl, rfl⟩
      · exact ⟨rawCalls, by simp only [model.examples, List.mem_cons, true_or, or_true],
          _, .tail _ (.tail _ (.head _)), rfl, rfl⟩
  grouped := by
    intro t ht sh hsh n hn hne
    simp only [model, types, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
    · rcases hsh with rfl | rfl
      · have at' {n : String} := grouped_of_starts (t := types[0]) (sh := types[0].shapes[0])
          (n := n) (g := twoClients) (.head _) (.head _) (.tail _ (.tail _ (.head _))) rfl rfl rfl rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl | rfl
        · exact at' (by decide : some 23 ≠ some 72)
        · exact at' (by decide : some 28 ≠ some 77)
        · exact at' (by decide : some 30 ≠ some 79)
        · exact at' (by decide : some 48 ≠ some 97)
        · exact absurd rfl hne
      · have at' {n : String} := grouped_of_starts (t := types[0]) (sh := types[0].shapes[1])
          (n := n) (g := chained) (.tail _ (.head _)) (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl
        · exact at' (by decide : some 23 ≠ some 52)
        · exact at' (by decide : some 25 ≠ some 54)
        · exact absurd rfl hne
    · cases hsh
      exact absurd (List.mem_singleton.1 hn) hne
    · rcases hsh with rfl | rfl
      · have at' {n : String} := grouped_of_starts (t := types[2]) (sh := types[2].shapes[0])
          (n := n) (g := rawCalls) (by simp only [model.examples, List.mem_cons, true_or, or_true])
          (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact at' (by decide : some 23 ≠ some 67)
        · exact absurd rfl hne
      · exact absurd (List.mem_singleton.1 hn) hne
  told_apart := ⟨twoClients, .head _, notRaw, by simp only [model.examples, List.mem_cons,
    true_or, or_true], _, .head _, fun _ h => absurd h List.not_mem_nil⟩

end Models.GoGrpcClient
