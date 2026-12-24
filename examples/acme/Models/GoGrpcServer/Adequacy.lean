module

public import Mitos.Core
public import Models.GoGrpcServer
public import Models.GoGrpcServer.Examples

@[expose] public section

namespace Models.GoGrpcServer

open Models.GoLex

set_option maxRecDepth 4000 in
theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  simp only [model.examples, List.forall_mem_cons]
  refine ⟨
    exact_of_entries (g := twoServers)
      [.registration (some (23, "q".toList)) (25, "RegisterAServer".toList),
        .handler (25, "RegisterAServer".toList) none (45, "T".toList),
        .registration (some (51, "z".toList)) (53, "RegisterBServer".toList),
        .handler (53, "RegisterBServer".toList) none (72, "U".toList)] rfl ?_,
    exact_of_entries (g := otherPackages)
      [.registration none (23, "RegisterAServer".toList),
        .handler (23, "RegisterAServer".toList) (some (43, "h".toList)) (45, "T".toList),
        .registration none (51, "RegisterBServer".toList),
        .handler (51, "RegisterBServer".toList) (some (70, "k".toList)) (72, "U".toList)] rfl ?_,
    exact_of_entries (g := variables)
      [.registration none (61, "RegisterAServer".toList),
        .handler (61, "RegisterAServer".toList) none (29, "T".toList),
        .registration none (84, "RegisterBServer".toList),
        .handler (84, "RegisterBServer".toList) (some (39, "k".toList)) (41, "U".toList)] rfl ?_,
    exact_of_entries (g := receivers)
      [.registration none (34, "RegisterAServer".toList),
        .handler (34, "RegisterAServer".toList) none (20, "T".toList),
        .registration none (81, "RegisterBServer".toList),
        .handler (81, "RegisterBServer".toList) none (67, "U".toList)] rfl ?_,
    exact_of_entries (g := onLines)
      [.registration none (23, "RegisterAServer".toList),
        .handler (23, "RegisterAServer".toList) none (57, "T".toList)] rfl ?_,
    exact_of_entries (g := handlerCalls)
      [.registration none (23, "RegisterAServer".toList),
        .handlerGap (23, "RegisterAServer".toList),
        .registration none (52, "RegisterBServer".toList),
        .handlerGap (52, "RegisterBServer".toList),
        .registration none (77, "RegisterCServer".toList),
        .handlerGap (77, "RegisterCServer".toList)] rfl ?_,
    exact_of_entries (g := notWhole)
      [.registration none (23, "RegisterAServer".toList),
        .handlerGap (23, "RegisterAServer".toList),
        .registration none (56, "RegisterBServer".toList),
        .handlerGap (56, "RegisterBServer".toList),
        .registration none (106, "RegisterCServer".toList),
        .handlerGap (106, "RegisterCServer".toList)] rfl ?_,
    exact_of_entries (g := threeArguments)
      [.registration none (23, "RegisterAServer".toList),
        .handlerGap (23, "RegisterAServer".toList),
        .registration none (63, "RegisterBServer".toList),
        .handlerGap (63, "RegisterBServer".toList)] rfl ?_,
    exact_of_entries (g := structLiteral)
      [.registration none (23, "RegisterAServer".toList),
        .handlerGap (23, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := localType)
      [.registration none (44, "RegisterAServer".toList),
        .handlerGap (44, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := localGroup)
      [.registration none (59, "RegisterAServer".toList),
        .handlerGap (59, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := typeParameter)
      [.registration none (33, "RegisterAServer".toList),
        .handlerGap (33, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := typeParameterOf)
      [.registration none (36, "RegisterAServer".toList),
        .handlerGap (36, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := variableSetAgain)
      [.registration none (47, "RegisterAServer".toList),
        .handlerGap (47, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := variableOfHeader)
      [.registration none (45, "RegisterAServer".toList),
        .handlerGap (45, "RegisterAServer".toList),
        .registration none (94, "RegisterBServer".toList),
        .handlerGap (94, "RegisterBServer".toList)] rfl ?_,
    exact_of_entries (g := variableOfBlock)
      [.registration none (41, "RegisterAServer".toList),
        .handlerGap (41, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := otherFunction)
      [.registration none (47, "RegisterAServer".toList),
        .handlerGap (47, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := receiverSetAgain)
      [.registration none (42, "RegisterAServer".toList),
        .handlerGap (42, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := shadowedHandler)
      [.registration none (26, "RegisterAServer".toList),
        .handlerGap (26, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := shadowedPackage)
      [.registrationGap (28, "RegisterAServer".toList),
        .handler (28, "RegisterAServer".toList) none (48, "T".toList),
        .registrationGap (58, "RegisterBServer".toList),
        .handler (58, "RegisterBServer".toList) none (78, "U".toList)] rfl ?_,
    exact_of_entries (g := registerValue)
      [.registrationGap (32, "RegisterAServer".toList),
        .registrationGap (65, "RegisterBServer".toList)] rfl ?_,
    exact_of_entries (g := byHand)
      [.registrationGap (25, "RegisterService".toList),
        .registrationGap (56, "RegisterService".toList)] rfl ?_,
    exact_of_entries (g := passedOn) [] rfl ?_,
    exact_of_entries (g := notPassedOn)
      [.registrationGap (70, "RegisterService".toList),
        .registrationGap (134, "RegisterService".toList)] rfl ?_,
    exact_of_entries (g := otherParameter)
      [.registrationGap (59, "RegisterService".toList),
        .registrationGap (115, "RegisterService".toList)] rfl ?_,
    exact_of_entries (g := declarations) [] rfl ?_,
    exact_of_entries (g := methods)
      [.method (8, "p".toList) (20, "A".toList) (23, "Get".toList),
        .method (8, "p".toList) (61, "B".toList) (64, "Watch".toList),
        .method (8, "p".toList) (92, "C".toList) (95, "Put".toList),
        .method (8, "p".toList) (127, "D".toList) (130, "List".toList)] rfl ?_,
    exact_of_entries (g := notMethods) [] rfl ?_,
    exact_of_entries (g := noPackage) [] rfl ?_,
    exact_of_entries (g := hidden)
      [.registration none (81, "RegisterAServer".toList),
        .handler (81, "RegisterAServer".toList) none (113, "T".toList)] rfl ?_,
    exact_of_entries (g := lineEnds)
      [.registrationGap (32, "RegisterAServer".toList),
        .registration none (91, "RegisterBServer".toList),
        .handlerGap (91, "RegisterBServer".toList)] rfl ?_,
    exact_of_entries (g := spaced)
      [.registrationGap (23, "RegisterAServer".toList),
        .registration none (50, "RegisterBServer".toList),
        .handlerGap (50, "RegisterBServer".toList)] rfl ?_,
    exact_of_entries (g := otherResults) [] rfl ?_,
    exact_of_entries (g := errorResults)
      [.method (8, "p".toList) (20, "A".toList) (23, "One".toList),
        .method (8, "p".toList) (49, "A".toList) (52, "Two".toList),
        .method (8, "p".toList) (83, "A".toList) (86, "Err".toList)] rfl ?_,
    exact_of_entries (g := receiverParameters)
      [.registration none (37, "RegisterAServer".toList),
        .handlerGap (37, "RegisterAServer".toList),
        .registration none (93, "RegisterBServer".toList),
        .handlerGap (93, "RegisterBServer".toList)] rfl ?_,
    exact_of_entries (g := lastParameter)
      [.registration none (40, "RegisterAServer".toList),
        .handlerGap (40, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := secondParameter)
      [.registration none (43, "RegisterAServer".toList),
        .handlerGap (43, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := bracketParameter)
      [.registration none (37, "RegisterAServer".toList),
        .handlerGap (37, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := sharedConstraint)
      [.registration none (33, "RegisterAServer".toList),
        .handlerGap (33, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := pointerConstraint)
      [.registration none (36, "RegisterAServer".toList),
        .handlerGap (36, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := sliceConstraint)
      [.registration none (37, "RegisterAServer".toList),
        .handlerGap (37, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := channelConstraint)
      [.registration none (42, "RegisterAServer".toList),
        .handlerGap (42, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := threeParameters)
      [.registration none (36, "RegisterAServer".toList),
        .handlerGap (36, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := typeUses)
      [.registration none (90, "RegisterAServer".toList),
        .handler (90, "RegisterAServer".toList) none (110, "T".toList)] rfl ?_,
    exact_of_entries (g := variadic)
      [.registration none (54, "RegisterAServer".toList),
        .handlerGap (54, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := shadowedRegister)
      [.registrationGap (18, "RegisterAServer".toList),
        .registrationGap (49, "RegisterAServer".toList),
        .handler (49, "RegisterAServer".toList) none (69, "T".toList)] rfl ?_,
    exact_of_entries (g := passedAndCalled)
      [.registrationGap (25, "RegisterAServer".toList),
        .registration none (43, "RegisterAServer".toList),
        .handler (43, "RegisterAServer".toList) none (63, "T".toList)] rfl ?_,
    exact_of_entries (g := afterFuncType)
      [.registration none (40, "RegisterAServer".toList),
        .handler (40, "RegisterAServer".toList) none (60, "T".toList)] rfl ?_,
    exact_of_entries (g := interfaceMethod)
      [.registrationGap (83, "RegisterService".toList)] rfl ?_,
    exact_of_entries (g := afterMethod)
      [.registrationGap (77, "RegisterService".toList),
        .registration none (146, "RegisterAServer".toList),
        .handlerGap (146, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := setLater)
      [.registrationGap (67, "RegisterService".toList)] rfl ?_,
    exact_of_entries (g := parameterElsewhere) [] rfl ?_,
    exact_of_entries (g := otherMethod)
      [.registrationGap (49, "RegisterService".toList)] rfl ?_,
    exact_of_entries (g := variableAssigned)
      [.registration none (41, "RegisterAServer".toList),
        .handlerGap (41, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := notReceiver)
      [.registration none (34, "RegisterAServer".toList),
        .handlerGap (34, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := inOwnLiteral)
      [.registration none (43, "RegisterAServer".toList),
        .handlerGap (43, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := otherQualifiers)
      [.registrationGap (27, "RegisterAServer".toList),
        .handler (27, "RegisterAServer".toList) none (47, "T".toList),
        .registrationGap (57, "RegisterBServer".toList),
        .handler (57, "RegisterBServer".toList) none (77, "U".toList)] rfl ?_,
    exact_of_entries (g := genericFunction) [] rfl ?_,
    exact_of_entries (g := inClosure)
      [.registration none (62, "RegisterAServer".toList),
        .handler (62, "RegisterAServer".toList) none (20, "T".toList)] rfl ?_,
    exact_of_entries (g := noBody)
      [.registration none (44, "RegisterAServer".toList),
        .handlerGap (44, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := afterCall)
      [.registration none (68, "RegisterAServer".toList),
        .handler (68, "RegisterAServer".toList) none (88, "U".toList)] rfl ?_,
    exact_of_entries (g := sameField)
      [.registrationGap (25, "RegisterAServer".toList),
        .registration none (48, "RegisterAServer".toList),
        .handler (48, "RegisterAServer".toList) none (68, "U".toList)] rfl ?_,
    exact_of_entries (g := fieldPassedOn)
      [.registrationGap (59, "RegisterService".toList)] rfl ?_,
    exact_of_entries (g := bracketedVariable)
      [.registrationGap (27, "RegisterAServer".toList),
        .handlerGap (27, "RegisterAServer".toList),
        .registrationGap (51, "RegisterAServer".toList),
        .handler (51, "RegisterAServer".toList) none (71, "T".toList)] rfl ?_,
    exact_of_entries (g := bracketedParameter)
      [.registrationGap (18, "RegisterAServer".toList),
        .handlerGap (18, "RegisterAServer".toList),
        .registrationGap (46, "RegisterAServer".toList),
        .handler (46, "RegisterAServer".toList) none (66, "T".toList)] rfl ?_,
    exact_of_entries (g := bracketedLast)
      [.registrationGap (23, "RegisterAServer".toList),
        .handlerGap (23, "RegisterAServer".toList),
        .registrationGap (46, "RegisterAServer".toList),
        .handler (46, "RegisterAServer".toList) none (66, "T".toList)] rfl ?_,
    exact_of_entries (g := bracketedGroup)
      [.registrationGap (39, "RegisterAServer".toList),
        .handlerGap (39, "RegisterAServer".toList),
        .registrationGap (62, "RegisterAServer".toList),
        .handler (62, "RegisterAServer".toList) none (82, "T".toList)] rfl ?_,
    exact_of_entries (g := bracketedType)
      [.registrationGap (16, "RegisterAServer".toList),
        .handlerGap (16, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := bracketedTypes)
      [.registrationGap (26, "RegisterAServer".toList),
        .handlerGap (26, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := bracketedField)
      [.registrationGap (35, "RegisterAServer".toList),
        .handlerGap (35, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := inGroup)
      [.registration none (38, "RegisterAServer".toList),
        .handler (38, "RegisterAServer".toList) none (58, "T".toList)] rfl ?_,
    exact_of_entries (g := bracketedConstant)
      [.registrationGap (17, "RegisterAServer".toList),
        .handlerGap (17, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := bracketedConstants)
      [.registrationGap (27, "RegisterAServer".toList),
        .handlerGap (27, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := setFunction)
      [.registrationGap (23, "RegisterAServer".toList),
        .registrationGap (45, "RegisterAServer".toList),
        .handler (45, "RegisterAServer".toList) none (65, "T".toList)] rfl ?_,
    exact_of_entries (g := forwardsAfterUse) [] rfl ?_,
    exact_of_entries (g := givenAway)
      [.registrationGap (73, "RegisterService".toList)] rfl ?_,
    exact_of_entries (g := otherLocalGroup)
      [.registration none (42, "RegisterAServer".toList),
        .handler (42, "RegisterAServer".toList) none (62, "T".toList)] rfl ?_,
    exact_of_entries (g := ownType)
      [.registration none (76, "RegisterAServer".toList),
        .handler (76, "RegisterAServer".toList) none (96, "T".toList)] rfl ?_,
    exact_of_entries (g := typeInBrackets)
      [.registration none (53, "RegisterAServer".toList),
        .handler (53, "RegisterAServer".toList) none (73, "T".toList)] rfl ?_,
    exact_of_entries (g := inLiteralType)
      [.registration none (48, "RegisterAServer".toList),
        .handler (48, "RegisterAServer".toList) none (68, "T".toList)] rfl ?_,
    exact_of_entries (g := conversions)
      [.registration none (23, "RegisterAServer".toList),
        .handlerGap (23, "RegisterAServer".toList),
        .registration none (49, "RegisterBServer".toList),
        .handlerGap (49, "RegisterBServer".toList),
        .registration none (77, "RegisterCServer".toList),
        .handlerGap (77, "RegisterCServer".toList),
        .registration none (104, "RegisterDServer".toList),
        .handlerGap (104, "RegisterDServer".toList)] rfl ?_,
    exact_of_entries (g := comparedVariable)
      [.registration none (38, "RegisterAServer".toList),
        .handlerGap (38, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := secondOfTwo)
      [.registration none (36, "RegisterAServer".toList),
        .handlerGap (36, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := receiverAfterCall)
      [.registration none (40, "RegisterAServer".toList),
        .handler (40, "RegisterAServer".toList) none (20, "T".toList)] rfl ?_,
    exact_of_entries (g := literalParameter)
      [.registration none (51, "RegisterAServer".toList),
        .handlerGap (51, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := usedInBlock)
      [.registration none (48, "RegisterAServer".toList),
        .handlerGap (48, "RegisterAServer".toList)] rfl ?_,
    exact_of_entries (g := namedError) [] rfl ?_,
    fun _ h => absurd h List.not_mem_nil⟩
  -- Expose the source as characters before kernel reduction, which decodes its UTF-8 once.
  all_goals
    simp only [twoServers, otherPackages, variables, receivers, onLines, handlerCalls, notWhole,
      threeArguments, structLiteral, localType, localGroup, typeParameter, typeParameterOf,
      variableSetAgain, variableOfHeader, variableOfBlock, otherFunction, receiverSetAgain,
      shadowedHandler, shadowedPackage, registerValue, byHand, passedOn, notPassedOn,
      otherParameter, declarations, methods, notMethods, noPackage, hidden, lineEnds, spaced,
      otherResults, errorResults, receiverParameters, lastParameter, secondParameter,
      bracketParameter, sharedConstraint, pointerConstraint, sliceConstraint, channelConstraint,
      threeParameters, typeUses, variadic, shadowedRegister, passedAndCalled, afterFuncType,
      interfaceMethod, afterMethod, setLater, parameterElsewhere, otherMethod, variableAssigned,
      notReceiver, inOwnLiteral, otherQualifiers, genericFunction, inClosure, noBody, afterCall,
      sameField, fieldPassedOn, bracketedVariable, bracketedParameter, bracketedLast,
      bracketedGroup, bracketedType, bracketedTypes, bracketedField, inGroup, bracketedConstant,
      bracketedConstants, setFunction, forwardsAfterUse, givenAway, otherLocalGroup, ownType,
      typeInBrackets, inLiteralType, conversions, comparedVariable, secondOfTwo, receiverAfterCall,
      literalParameter, usedInBlock, namedError]
    repeat rw [String.toList_ofList]
    decide +kernel

theorem regs_meant (a b : Place) : (regs a b).Meant model.types := ⟨rfl, rfl⟩

theorem gives_meant (a b : Place) : (gives a b).Meant model.types := ⟨rfl, rfl⟩

theorem regsOwn_meant (a : Place) : (regsOwn a).Meant model.types := ⟨rfl, rfl⟩

theorem givesOf_meant (a b c : Place) : (givesOf a b c).Meant model.types := ⟨rfl, rfl⟩

theorem handlerMissed_meant (a : Place) : (handlerMissed a).Meant model.types := ⟨rfl, rfl⟩

theorem regMissed_meant (a : Place) : (regMissed a).Meant model.types := ⟨rfl, rfl⟩

theorem mayHandle_meant (a b c : Place) : (mayHandle a b c).Meant model.types := ⟨rfl, rfl⟩

/-- A file has one package. -/
theorem grouped_package {g : Mitos.GoldenFile} {a b : Mitos.Observation}
    (hg : g ∈ model.examples.golden) (ha : a ∈ g.observations) (hb : b ∈ g.observations)
    (hne : a ≠ b) (hat : a.type = "go.method") (hbt : b.type = "go.method")
    (han : a.names = ["package", "type", "method"]) (hbn : b.names = ["package", "type", "method"]) :
    Mitos.Grouped model model.examples types[4] types[4].shapes[0] "package" := by
  refine .inl ⟨g, hg, a, ha, b, hb, hne, hat, hbt, han, hbn, .inr ?_⟩
  rintro s _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hxt hyt - -
  rw [states_package hx hxt, states_package hy hyt]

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
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun _ h => absurd h List.not_mem_nil⟩
    all_goals
      simp only [twoServers, otherPackages, variables, receivers, onLines, handlerCalls, notWhole,
        threeArguments, structLiteral, localType, localGroup, typeParameter, typeParameterOf,
        variableSetAgain, variableOfHeader, variableOfBlock, otherFunction, receiverSetAgain,
        shadowedHandler, shadowedPackage, registerValue, byHand, passedOn, notPassedOn,
        otherParameter, declarations, methods, notMethods, noPackage, hidden, lineEnds, spaced,
        otherResults, errorResults, receiverParameters, lastParameter, secondParameter,
        bracketParameter, sharedConstraint, pointerConstraint, sliceConstraint, channelConstraint,
        threeParameters, typeUses, variadic, shadowedRegister, passedAndCalled, afterFuncType,
        interfaceMethod, afterMethod, setLater, parameterElsewhere, otherMethod, variableAssigned,
        notReceiver, inOwnLiteral, otherQualifiers, genericFunction, inClosure, noBody, afterCall,
        sameField, fieldPassedOn, bracketedVariable, bracketedParameter, bracketedLast,
        bracketedGroup, bracketedType, bracketedTypes, bracketedField, inGroup, bracketedConstant,
        bracketedConstants, setFunction, forwardsAfterUse, givenAway, otherLocalGroup, ownType,
        typeInBrackets, inLiteralType, conversions, comparedVariable, secondOfTwo,
        receiverAfterCall, literalParameter, usedInBlock, namedError,
        List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, regs_meant,
        gives_meant, regsOwn_meant, givesOf_meant, handlerMissed_meant, regMissed_meant,
        mayHandle_meant]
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
    rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
    · rcases hsh with rfl | rfl
      · exact ⟨twoServers, .head _, _, .head _, rfl, rfl⟩
      · exact ⟨otherPackages, .tail _ (.head _), _, .head _, rfl, rfl⟩
    · cases hsh
      exact ⟨shadowedPackage, by simp only [model.examples, List.mem_cons, true_or, or_true],
          _, .head _, rfl, rfl⟩
    · rcases hsh with rfl | rfl
      · exact ⟨twoServers, .head _, _, .tail _ (.head _), rfl, rfl⟩
      · exact ⟨otherPackages, .tail _ (.head _), _, .tail _ (.head _), rfl, rfl⟩
    · cases hsh
      exact ⟨handlerCalls, by simp only [model.examples, List.mem_cons, true_or, or_true],
          _, .tail _ (.head _), rfl, rfl⟩
    · cases hsh
      exact ⟨methods, by simp only [model.examples, List.mem_cons, true_or, or_true],
          _, .head _, rfl, rfl⟩
  grouped := by
    intro t ht sh hsh n hn hne
    simp only [model, types, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
    · rcases hsh with rfl | rfl
      · have at' {n : String} := grouped_of_starts (t := types[0]) (sh := types[0].shapes[0])
          (n := n) (g := twoServers) (.head _) (.head _) (.tail _ (.tail _ (.head _))) rfl rfl rfl rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact at' (by decide : some 23 ≠ some 51)
        · exact absurd rfl hne
      · exact absurd (List.mem_singleton.1 hn) hne
    · cases hsh
      exact absurd (List.mem_singleton.1 hn) hne
    · rcases hsh with rfl | rfl
      · have at' {n : String} := grouped_of_starts (t := types[2]) (sh := types[2].shapes[0])
          (n := n) (g := twoServers) (.head _) (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) rfl rfl rfl rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact absurd rfl hne
        · exact at' (by decide : some 45 ≠ some 72)
      · have at' {n : String} := grouped_of_starts (t := types[2]) (sh := types[2].shapes[1])
          (n := n) (g := otherPackages) (.tail _ (.head _)) (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) rfl rfl rfl rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact at' (by decide : some 43 ≠ some 70)
        · exact at' (by decide : some 45 ≠ some 72)
    · cases hsh
      exact absurd (List.mem_singleton.1 hn) hne
    · cases hsh
      have at' {n : String} := grouped_of_starts (t := types[4]) (sh := types[4].shapes[0])
        (n := n) (g := methods) (by simp only [model.examples, List.mem_cons, true_or, or_true])
        (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl
      · exact grouped_package (g := methods)
          (by simp only [model.examples, List.mem_cons, true_or, or_true])
          (.head _) (.tail _ (.head _))
          (fun h => absurd (congrArg (fun o => ((o.field? "method").map (·.span.start)).getD 0) h)
            (by decide : (23 : Nat) ≠ 64)) rfl rfl rfl rfl
      · exact at' (by decide : some 20 ≠ some 61)
      · exact absurd rfl hne
  told_apart := ⟨twoServers, .head _, passedOn, by simp only [model.examples, List.mem_cons,
    true_or, or_true], _, .head _, fun _ h => absurd h List.not_mem_nil⟩

end Models.GoGrpcServer
