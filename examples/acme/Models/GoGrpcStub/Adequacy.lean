module

public import Mitos.Core
public import Models.GoGrpcStub
public import Models.GoGrpcStub.Examples

@[expose] public section

namespace Models.GoGrpcStub

open Models.GoLex Models.GoPattern

set_option maxRecDepth 4000 in
theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  simp only [model.examples, List.forall_mem_cons]
  refine ⟨
    exact_of_entries (g := constantNames)
      [.method (8, "p".toList) (106, "NewAClient".toList) (188, "aClient".toList)
          (197, "Get".toList) (some (262, "A_Get_FullMethodName".toList))
          (44, "/a.v1.A/Get".toList),
        .method (8, "p".toList) (300, "NewBClient".toList) (382, "bClient".toList)
          (391, "Watch".toList) (some (484, "B_Watch_FullMethodName".toList))
          (84, "/a.v1.B/Watch".toList)] rfl ?_,
    exact_of_entries (g := literalNames)
      [.method (8, "p".toList) (16, "NewAClient".toList) (98, "aClient".toList)
          (107, "Get".toList) none (173, "/a.v1.A/Get".toList),
        .method (8, "p".toList) (203, "NewBClient".toList) (285, "bClient".toList)
          (294, "Watch".toList) none (388, "/a.v1.B/Watch".toList)] rfl ?_,
    exact_of_entries (g := oldCalls)
      [.gap (8, "p".toList) (16, "NewAClient".toList) (98, "aClient".toList) (107, "Get".toList),
        .gap (8, "p".toList) (209, "NewBClient".toList) (291, "bClient".toList)
          (300, "Watch".toList)] rfl ?_,
    exact_of_entries (g := services)
      [.service (8, "p".toList) (16, "RegisterAServer".toList) (92, "A_ServiceDesc".toList)
          (262, "a.v1.A".toList),
        .service (8, "p".toList) (119, "RegisterBServer".toList) (186, "_B_serviceDesc".toList)
          (327, "a.v1.B".toList)] rfl ?_,
    exact_of_entries (g := joinedLiteral)
      [.gap (8, "p".toList) (16, "NewAClient".toList) (98, "aClient".toList) (107, "Get".toList)] rfl ?_,
    exact_of_entries (g := joinedConstant)
      [.gap (8, "p".toList) (45, "NewAClient".toList) (127, "aClient".toList)
          (136, "Get".toList)] rfl ?_,
    exact_of_entries (g := escapedName)
      [.gap (8, "p".toList) (16, "NewAClient".toList) (98, "aClient".toList) (107, "Get".toList)] rfl ?_,
    exact_of_entries (g := constantOfAnotherFile)
      [.gap (8, "p".toList) (16, "NewAClient".toList) (98, "aClient".toList) (107, "Get".toList)] rfl ?_,
    exact_of_entries (g := constantSetTwice)
      [.gap (8, "p".toList) (78, "NewAClient".toList) (160, "aClient".toList)
          (169, "Get".toList)] rfl ?_,
    exact_of_entries (g := variableName)
      [.gap (8, "p".toList) (50, "NewAClient".toList) (132, "aClient".toList)
          (141, "Get".toList)] rfl ?_,
    exact_of_entries (g := setInFunction)
      [.gap (8, "p".toList) (65, "NewAClient".toList) (147, "aClient".toList)
          (156, "Get".toList)] rfl ?_,
    exact_of_entries (g := setAfterType)
      [.gap (8, "p".toList) (78, "NewAClient".toList) (160, "aClient".toList)
          (169, "Get".toList)] rfl ?_,
    exact_of_entries (g := constantsOnOneLine)
      [.method (8, "p".toList) (61, "NewAClient".toList) (143, "aClient".toList)
          (152, "Get".toList) (some (217, "n".toList)) (23, "/a.v1.A/Get".toList),
        .method (8, "p".toList) (61, "NewAClient".toList) (240, "aClient".toList)
          (249, "Put".toList) (some (293, "m".toList)) (42, "/a.v1.A/Put".toList)] rfl ?_,
    exact_of_entries (g := emptyName)
      [.gap (8, "p".toList) (16, "NewAClient".toList) (98, "aClient".toList) (107, "Get".toList)] rfl ?_,
    exact_of_entries (g := twoCalls)
      [.gap (8, "p".toList) (16, "NewAClient".toList) (98, "aClient".toList) (107, "Get".toList)] rfl ?_,
    exact_of_entries (g := callOfAnother)
      [.gap (8, "p".toList) (16, "NewAClient".toList) (98, "aClient".toList) (107, "Get".toList)] rfl ?_,
    exact_of_entries (g := callInFunctionLiteral)
      [.gap (8, "p".toList) (16, "NewAClient".toList) (98, "aClient".toList) (107, "Get".toList)] rfl ?_,
    exact_of_entries (g := otherField)
      [.gap (8, "p".toList) (16, "NewAClient".toList) (98, "aClient".toList) (107, "Get".toList)] rfl ?_,
    exact_of_entries (g := otherCall)
      [.gap (8, "p".toList) (16, "NewAClient".toList) (98, "aClient".toList) (107, "Get".toList)] rfl ?_,
    exact_of_entries (g := otherStream)
      [.gap (8, "p".toList) (16, "NewAClient".toList) (98, "aClient".toList) (107, "Get".toList)] rfl ?_,
    exact_of_entries (g := otherConstructors) [] rfl ?_,
    exact_of_entries (g := valueReceiver) [] rfl ?_,
    exact_of_entries (g := noConstructor) [] rfl ?_,
    exact_of_entries (g := twoConstructors) [] rfl ?_,
    exact_of_entries (g := unnamedConstructor)
      [.method (8, "p".toList) (16, "NewAClient".toList) (146, "aClient".toList)
          (155, "Get".toList) none (221, "/a.v1.A/Get".toList)] rfl ?_,
    exact_of_entries (g := hidden)
      [.method (8, "p".toList) (73, "NewAClient".toList) (188, "aClient".toList)
          (197, "Get".toList) none (263, "/a.v1.A/Get".toList)] rfl ?_,
    exact_of_entries (g := descriptorSetTwice) [] rfl ?_,
    exact_of_entries (g := descriptorOfAnotherFile) [] rfl ?_,
    exact_of_entries (g := otherDescriptor) [] rfl ?_,
    exact_of_entries (g := renamedDescriptor) [] rfl ?_,
    exact_of_entries (g := twoRegistrations) [] rfl ?_,
    exact_of_entries (g := descriptorByValue) [] rfl ?_,
    exact_of_entries (g := otherRegister) [] rfl ?_,
    exact_of_entries (g := noPackage) [] rfl ?_,
    fun _ h => absurd h List.not_mem_nil⟩
  -- Expose the source as characters before kernel reduction, which decodes its UTF-8 once.
  all_goals
    simp only [constantNames, literalNames, oldCalls, services, joinedLiteral, joinedConstant, escapedName,
      constantOfAnotherFile, constantSetTwice, variableName, setInFunction, setAfterType,
      constantsOnOneLine, emptyName, twoCalls, callOfAnother, callInFunctionLiteral, otherField,
      otherCall, otherStream, otherConstructors, valueReceiver, noConstructor, twoConstructors,
      unnamedConstructor, hidden, descriptorSetTwice, descriptorOfAnotherFile, otherDescriptor,
      renamedDescriptor, twoRegistrations, descriptorByValue, otherRegister, noPackage, clause,
      newA, newB, tail, constants, getA, watchB, oldInvoke, oldStream, gapOf, registerA,
      registerB, descriptorA, String.toList_append]
    repeat rw [String.toList_ofList]
    decide +kernel

theorem sends_meant (p c r m o : Place) : (sends p c r m o).Meant types :=
  ⟨congrArg some (congrArg (Mitos.Identity.mk "grpc-method") (by simp [Place.field])), rfl⟩

theorem sendsBy_meant (p c r m k o : Place) : (sendsBy p c r m k o).Meant types :=
  ⟨congrArg some (congrArg (Mitos.Identity.mk "grpc-method") (by simp [Place.field])), rfl⟩

theorem misses_meant (p c r m : Place) : (misses p c r m).Meant types := ⟨rfl, rfl⟩

theorem serves_meant (p r d s : Place) : (serves p r d s).Meant types := ⟨rfl, rfl⟩

/-- A file has one package. -/
theorem grouped_package (t : Mitos.ObsType) (sh : Mitos.Shape) {g : Mitos.GoldenFile}
    {a b : Mitos.Observation} (hg : g ∈ model.examples.golden) (ha : a ∈ g.observations)
    (hb : b ∈ g.observations) (hne : a ≠ b) (hat : a.type = t.name) (hbt : b.type = t.name)
    (han : a.names = sh.fields) (hbn : b.names = sh.fields) :
    Mitos.Grouped model model.examples t sh "package" := by
  refine .inl ⟨g, hg, a, ha, b, hb, hne, hat, hbt, han, hbn, .inr ?_⟩
  rintro s _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ - - - -
  rw [states_package hx, states_package hy]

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
    simp only [model.examples, List.forall_mem_cons, constantNames, literalNames, oldCalls, services,
      joinedLiteral, joinedConstant, escapedName, constantOfAnotherFile, constantSetTwice,
      variableName, setInFunction, setAfterType, constantsOnOneLine, emptyName, twoCalls,
      callOfAnother, callInFunctionLiteral, otherField, otherCall, otherStream, otherConstructors,
      valueReceiver, noConstructor, twoConstructors, unnamedConstructor, hidden,
      descriptorSetTwice, descriptorOfAnotherFile, otherDescriptor, renamedDescriptor,
      twoRegistrations, descriptorByValue, otherRegister, noPackage, gapOf, model, sends_meant,
      sendsBy_meant, misses_meant, serves_meant, List.not_mem_nil, false_implies, implies_true,
      and_true]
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
    rcases ht with rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
    · rcases hsh with rfl | rfl
      · exact ⟨literalNames, .tail _ (.head _), _, .head _, rfl, rfl⟩
      · exact ⟨constantNames, .head _, _, .head _, rfl, rfl⟩
    · cases hsh
      exact ⟨oldCalls, .tail _ (.tail _ (.head _)), _, .head _, rfl, rfl⟩
    · cases hsh
      exact ⟨services, .tail _ (.tail _ (.tail _ (.head _))), _, .head _, rfl, rfl⟩
  grouped := by
    intro t ht sh hsh n hn hne
    simp only [model, types, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
    · rcases hsh with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      · have at' {n : String} := grouped_of_starts (t := types[0]) (sh := types[0].shapes[0]) (n := n)
          (g := literalNames) (.tail _ (.head _)) (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
        rcases hn with rfl | rfl | rfl | rfl | rfl
        · exact grouped_package _ _ (g := literalNames) (.tail _ (.head _)) (.head _)
            (.tail _ (.head _)) (fun h => absurd (congrArg (fun o => ((o.field? "method").map
              (·.span.start)).getD 0) h) (by decide : (107 : Nat) ≠ 294)) rfl rfl rfl rfl
        · exact at' (by decide : some 16 ≠ some 203)
        · exact at' (by decide : some 98 ≠ some 285)
        · exact absurd rfl hne
        · exact at' (by decide : some 173 ≠ some 388)
      · have at' {n : String} := grouped_of_starts (t := types[0]) (sh := types[0].shapes[1]) (n := n)
          (g := constantNames) (.head _) (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
        rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
        · exact grouped_package _ _ (g := constantNames) (.head _) (.head _)
            (.tail _ (.head _)) (fun h => absurd (congrArg (fun o => ((o.field? "method").map
              (·.span.start)).getD 0) h) (by decide : (197 : Nat) ≠ 391)) rfl rfl rfl rfl
        · exact at' (by decide : some 106 ≠ some 300)
        · exact at' (by decide : some 188 ≠ some 382)
        · exact absurd rfl hne
        · exact at' (by decide : some 262 ≠ some 484)
        · exact at' (by decide : some 44 ≠ some 84)
    · cases hsh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      have at' {n : String} := grouped_of_starts (t := types[1]) (sh := types[1].shapes[0]) (n := n)
        (g := oldCalls) (.tail _ (.tail _ (.head _))) (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
      rcases hn with rfl | rfl | rfl | rfl
      · exact grouped_package _ _ (g := oldCalls) (.tail _ (.tail _ (.head _))) (.head _)
          (.tail _ (.head _)) (fun h => absurd (congrArg (fun o => ((o.field? "method").map
            (·.span.start)).getD 0) h) (by decide : (107 : Nat) ≠ 300)) rfl rfl rfl rfl
      · exact at' (by decide : some 16 ≠ some 209)
      · exact at' (by decide : some 98 ≠ some 291)
      · exact absurd rfl hne
    · cases hsh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      have at' {n : String} := grouped_of_starts (t := types[2]) (sh := types[2].shapes[0]) (n := n)
        (g := services) (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.tail _ (.head _))
        rfl rfl rfl rfl
      rcases hn with rfl | rfl | rfl | rfl
      · exact grouped_package _ _ (g := services) (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
          (.tail _ (.head _)) (fun h => absurd (congrArg (fun o => ((o.field? "register").map
            (·.span.start)).getD 0) h) (by decide : (16 : Nat) ≠ 119)) rfl rfl rfl rfl
      · exact absurd rfl hne
      · exact at' (by decide : some 92 ≠ some 186)
      · exact at' (by decide : some 262 ≠ some 327)
  told_apart := ⟨constantNames, .head _, noPackage, by simp only [model.examples, List.mem_cons,
    true_or, or_true], _, .head _, fun _ h => absurd h List.not_mem_nil⟩

end Models.GoGrpcStub
