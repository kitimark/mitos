module

public import Mitos.Core
public import Models.GoGrpcConn
public import Models.GoGrpcConn.Examples

@[expose] public section

namespace Models.GoGrpcConn

open Models.GoLex

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  simp only [model.examples, List.forall_mem_cons]
  refine ⟨
    exact_of_entries (g := twoConnections)
      [.connection (82, "NewClient".toList) (67, "a".toList) (103, "NORTH".toList)
          (some (156, "NewAClient".toList)) (167, "a".toList),
        .connection (128, "Dial".toList) (113, "b".toList) (144, "SOUTH".toList)
          (some (173, "NewBClient".toList)) (184, "b".toList),
        .connection (82, "NewClient".toList) (67, "a".toList) (103, "NORTH".toList) none
          (188, "a".toList),
        .connection (128, "Dial".toList) (113, "b".toList) (144, "SOUTH".toList) none
          (215, "b".toList)] rfl ?_,
    exact_of_entries (g := otherConnections)
      [.gap (some (69, "NewAClient".toList)) (80, "s".toList),
        .gap (some (91, "NewBClient".toList)) (102, "dial".toList),
        .gap (some (114, "NewCClient".toList)) (125, "conn".toList),
        .gap none (134, "cc".toList),
        .gap none (162, "cc".toList)] rfl ?_,
    exact_of_entries (g := program)
      [.main (8, "main".toList)] rfl ?_,
    exact_of_entries (g := programInComment) [] rfl ?_,
    exact_of_entries (g := noImport) [] rfl ?_,
    exact_of_entries (g := withContext)
      [.connection (82, "DialContext".toList) (67, "a".toList) (114, "K".toList)
          (some (213, "NewAClient".toList)) (224, "a".toList),
        .gap (some (230, "NewBClient".toList)) (241, "b".toList),
        .gap (some (247, "NewCClient".toList)) (258, "c".toList)] rfl ?_,
    exact_of_entries (g := importNames)
      [.connection (90, "NewClient".toList) (76, "a".toList) (112, "K".toList)
          (some (204, "NewAClient".toList)) (215, "a".toList),
        .gap (some (221, "NewBClient".toList)) (232, "b".toList),
        .gap (some (238, "NewCClient".toList)) (249, "c".toList)] rfl ?_,
    exact_of_entries (g := singleImports)
      [.connection (86, "NewClient".toList) (68, "conn".toList) (107, "K".toList)
          (some (115, "NewAClient".toList)) (126, "conn".toList)] rfl ?_,
    exact_of_entries (g := groupedNames)
      [.connection (88, "NewClient".toList) (71, "conn".toList) (109, "K".toList)
          (some (117, "NewAClient".toList)) (128, "conn".toList)] rfl ?_,
    exact_of_entries (g := namesTaken)
      [.gap (some (176, "NewAClient".toList)) (187, "a".toList),
        .gap (some (193, "NewBClient".toList)) (204, "b".toList)] rfl ?_,
    exact_of_entries (g := dotImport)
      [.gap (some (150, "NewAClient".toList)) (161, "a".toList),
        .gap (some (167, "NewBClient".toList)) (178, "b".toList)] rfl ?_,
    exact_of_entries (g := shadowedGrpc)
      [.gap (some (120, "NewAClient".toList)) (131, "conn".toList)] rfl ?_,
    exact_of_entries (g := shadowedOs)
      [.gap (some (118, "NewAClient".toList)) (129, "conn".toList)] rfl ?_,
    exact_of_entries (g := fieldsOfTheName)
      [.gap (some (157, "NewAClient".toList)) (168, "a".toList),
        .gap (some (174, "NewBClient".toList)) (185, "b".toList)] rfl ?_,
    exact_of_entries (g := withCredentials)
      [.connection (82, "NewClient".toList) (67, "a".toList) (103, "K".toList)
          (some (271, "NewAClient".toList)) (282, "a".toList),
        .connection (164, "NewClient".toList) (149, "b".toList) (188, "L".toList)
          (some (288, "NewBClient".toList)) (299, "b".toList)] rfl ?_,
    exact_of_entries (g := withDialer)
      [.gap (some (241, "NewAClient".toList)) (252, "a".toList),
        .gap (some (258, "NewBClient".toList)) (269, "b".toList)] rfl ?_,
    exact_of_entries (g := unknownOptions)
      [.gap (some (356, "NewAClient".toList)) (367, "a".toList),
        .gap (some (373, "NewBClient".toList)) (384, "b".toList),
        .gap (some (390, "NewCClient".toList)) (401, "c".toList),
        .gap (some (407, "NewDClient".toList)) (418, "d".toList)] rfl ?_,
    exact_of_entries (g := otherTargets)
      [.gap (some (261, "NewAClient".toList)) (272, "a".toList),
        .gap (some (278, "NewBClient".toList)) (289, "b".toList),
        .gap (some (295, "NewCClient".toList)) (306, "c".toList),
        .gap (some (312, "NewDClient".toList)) (323, "d".toList),
        .gap (some (329, "NewEClient".toList)) (340, "e".toList)] rfl ?_,
    exact_of_entries (g := otherKeys)
      [.gap (some (290, "NewAClient".toList)) (301, "a".toList),
        .gap (some (307, "NewBClient".toList)) (318, "b".toList),
        .gap (some (324, "NewCClient".toList)) (335, "c".toList),
        .gap (some (341, "NewDClient".toList)) (352, "d".toList),
        .gap (some (358, "NewEClient".toList)) (369, "e".toList)] rfl ?_,
    exact_of_entries (g := otherFunctions)
      [.gap (some (234, "NewAClient".toList)) (245, "a".toList),
        .gap (some (251, "NewBClient".toList)) (262, "b".toList),
        .gap (some (268, "NewCClient".toList)) (279, "c".toList),
        .gap (some (285, "NewDClient".toList)) (296, "d".toList)] rfl ?_,
    exact_of_entries (g := openedInHeader)
      [.gap (some (132, "NewAClient".toList)) (143, "conn".toList)] rfl ?_,
    exact_of_entries (g := setAgain)
      [.gap (some (128, "NewAClient".toList)) (139, "conn".toList)] rfl ?_,
    exact_of_entries (g := setAfterUse)
      [.gap (some (114, "NewAClient".toList)) (125, "conn".toList)] rfl ?_,
    exact_of_entries (g := openedAgain)
      [.gap (some (114, "NewAClient".toList)) (125, "conn".toList),
        .connection (149, "Dial".toList) (132, "conn".toList) (165, "L".toList)
          (some (173, "NewBClient".toList)) (184, "conn".toList)] rfl ?_,
    exact_of_entries (g := addressTaken)
      [.gap (some (127, "NewAClient".toList)) (138, "conn".toList)] rfl ?_,
    exact_of_entries (g := throughPointer)
      [.gap (some (124, "NewAClient".toList)) (135, "a".toList),
        .gap (some (198, "NewBClient".toList)) (209, "b".toList)] rfl ?_,
    exact_of_entries (g := declaredAgain)
      [.gap (some (134, "NewAClient".toList)) (145, "conn".toList)] rfl ?_,
    exact_of_entries (g := setInArguments)
      [.gap (some (185, "NewAClient".toList)) (196, "conn".toList)] rfl ?_,
    exact_of_entries (g := usedInArguments)
      [.gap (some (155, "NewAClient".toList)) (166, "conn".toList)] rfl ?_,
    exact_of_entries (g := usedBefore)
      [.gap (some (69, "NewAClient".toList)) (80, "conn".toList),
        .connection (105, "NewClient".toList) (87, "conn".toList) (126, "K".toList)
          (some (134, "NewBClient".toList)) (145, "conn".toList)] rfl ?_,
    exact_of_entries (g := setBefore)
      [.connection (111, "NewClient".toList) (93, "conn".toList) (132, "K".toList)
          (some (140, "NewAClient".toList)) (151, "conn".toList)] rfl ?_,
    exact_of_entries (g := setByLiteral)
      [.gap (some (156, "NewAClient".toList)) (167, "conn".toList)] rfl ?_,
    exact_of_entries (g := addressBefore)
      [.gap (some (142, "NewAClient".toList)) (153, "conn".toList)] rfl ?_,
    exact_of_entries (g := bracketedAddress)
      [.gap (some (131, "NewAClient".toList)) (142, "a".toList),
        .connection (196, "NewClient".toList) (181, "b".toList) (217, "K".toList)
          (some (225, "NewBClient".toList)) (236, "b".toList)] rfl ?_,
    exact_of_entries (g := lateResult)
      [.gap (some (148, "NewAClient".toList)) (159, "conn".toList)] rfl ?_,
    exact_of_entries (g := inLiteral)
      [.connection (85, "NewClient".toList) (67, "conn".toList) (106, "K".toList)
          (some (126, "NewAClient".toList)) (137, "conn".toList)] rfl ?_,
    exact_of_entries (g := twoFunctions)
      [.connection (125, "NewClient".toList) (107, "conn".toList) (146, "K".toList)
          (some (166, "NewAClient".toList)) (177, "conn".toList)] rfl ?_,
    exact_of_entries (g := otherBlock)
      [.gap (some (121, "NewAClient".toList)) (132, "conn".toList)] rfl ?_,
    exact_of_entries (g := clauses)
      [.connection (105, "NewClient".toList) (87, "conn".toList) (126, "K".toList)
          (some (135, "NewAClient".toList)) (146, "conn".toList),
        .connection (181, "Dial".toList) (163, "conn".toList) (197, "L".toList)
          (some (206, "NewBClient".toList)) (217, "conn".toList),
        .gap (some (237, "NewCClient".toList)) (248, "conn".toList)] rfl ?_,
    exact_of_entries (g := sameField)
      [.connection (97, "NewClient".toList) (79, "conn".toList) (118, "K".toList)
          (some (150, "NewAClient".toList)) (161, "conn".toList),
        .gap (some (174, "NewBClient".toList)) (185, "x".toList),
        .gap none (196, "conn".toList)] rfl ?_,
    exact_of_entries (g := partOfConnection)
      [.gap (some (114, "NewAClient".toList)) (125, "conn".toList),
        .connection (85, "NewClient".toList) (67, "conn".toList) (106, "K".toList)
          (some (136, "NewBClient".toList)) (147, "conn".toList)] rfl ?_,
    exact_of_entries (g := spaced)
      [.gap (some (232, "NewAClient".toList)) (243, "a".toList),
        .gap (some (249, "NewBClient".toList)) (260, "b".toList),
        .gap (some (266, "NewCClient".toList)) (277, "c".toList)] rfl ?_,
    exact_of_entries (g := noUses) [] rfl ?_,
    fun _ h => absurd h List.not_mem_nil⟩
  -- Expose the source as characters before kernel reduction, which decodes its UTF-8 once.
  all_goals
    simp only [
      twoConnections, otherConnections, program, programInComment, noImport, withContext,
      importNames, singleImports, groupedNames, namesTaken, dotImport, shadowedGrpc, shadowedOs,
      fieldsOfTheName, withCredentials, withDialer, unknownOptions, otherTargets, otherKeys,
      otherFunctions, openedInHeader, setAgain, setAfterUse, openedAgain, addressTaken,
      throughPointer, declaredAgain, setInArguments, usedInArguments, usedBefore, setBefore,
      setByLiteral, addressBefore, bracketedAddress, lateResult, inLiteral, twoFunctions,
      otherBlock, clauses, sameField, partOfConnection, spaced, noUses]
    repeat rw [String.toList_ofList]
    decide +kernel

theorem held_meant (a b c d e : Place) : (held a b c d e).Meant model.types := ⟨rfl, rfl⟩

theorem heldRaw_meant (a b c d : Place) : (heldRaw a b c d).Meant model.types := ⟨rfl, rfl⟩

theorem missed_meant (a b : Place) : (missed a b).Meant model.types := ⟨rfl, rfl⟩

theorem missedRaw_meant (a : Place) : (missedRaw a).Meant model.types := ⟨rfl, rfl⟩

theorem inProgram_meant (a : Place) : (inProgram a).Meant model.types := ⟨rfl, rfl⟩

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
    refine ⟨
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun _ h => absurd h List.not_mem_nil⟩
    all_goals
      simp only [
        twoConnections, otherConnections, program, programInComment, noImport, withContext,
        importNames, singleImports, groupedNames, namesTaken, dotImport, shadowedGrpc, shadowedOs,
        fieldsOfTheName, withCredentials, withDialer, unknownOptions, otherTargets, otherKeys,
        otherFunctions, openedInHeader, setAgain, setAfterUse, openedAgain, addressTaken,
        throughPointer, declaredAgain, setInArguments, usedInArguments, usedBefore, setBefore,
        setByLiteral, addressBefore, bracketedAddress, lateResult, inLiteral, twoFunctions,
        otherBlock, clauses, sameField, partOfConnection, spaced, noUses,
        List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, held_meant,
        heldRaw_meant, missed_meant, missedRaw_meant, inProgram_meant]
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
    rw [states_unique he he' (isMain_eq _ _ ht) h]
  shown := by
    intro t ht sh hsh
    simp only [model, types, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
    · rcases hsh with rfl | rfl
      · exact ⟨twoConnections, .head _, _, .head _, rfl, rfl⟩
      · exact ⟨twoConnections, .head _, _, .tail _ (.tail _ (.head _)), rfl, rfl⟩
    · rcases hsh with rfl | rfl
      · exact ⟨otherConnections, .tail _ (.head _), _, .head _, rfl, rfl⟩
      · exact ⟨otherConnections, .tail _ (.head _), _, .tail _ (.tail _ (.tail _ (.head _))), rfl, rfl⟩
    · cases hsh
      exact ⟨program, .tail _ (.tail _ (.head _)), _, .head _, rfl, rfl⟩
  grouped := by
    intro t ht sh hsh n hn hne
    simp only [model, types, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
    · rcases hsh with rfl | rfl
      · have at' {n : String} := grouped_of_starts (t := types[0]) (sh := types[0].shapes[0])
          (n := n) (g := twoConnections) (.head _) (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl | rfl
        · exact at' (by decide : some 82 ≠ some 128)
        · exact at' (by decide : some 67 ≠ some 113)
        · exact at' (by decide : some 103 ≠ some 144)
        · exact at' (by decide : some 156 ≠ some 173)
        · exact absurd rfl hne
      · have at' {n : String} := grouped_of_starts (t := types[0]) (sh := types[0].shapes[1])
          (n := n) (g := twoConnections) (.head _) (.tail _ (.tail _ (.head _)))
          (.tail _ (.tail _ (.tail _ (.head _)))) rfl rfl rfl rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl
        · exact at' (by decide : some 82 ≠ some 128)
        · exact at' (by decide : some 67 ≠ some 113)
        · exact at' (by decide : some 103 ≠ some 144)
        · exact absurd rfl hne
    · rcases hsh with rfl | rfl
      · have at' {n : String} := grouped_of_starts (t := types[1]) (sh := types[1].shapes[0])
          (n := n) (g := otherConnections) (.tail _ (.head _)) (.head _) (.tail _ (.head _))
          rfl rfl rfl rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact at' (by decide : some 69 ≠ some 91)
        · exact absurd rfl hne
      · exact absurd (List.mem_singleton.1 hn) hne
    · cases hsh
      exact absurd (List.mem_singleton.1 hn) hne
  told_apart := ⟨twoConnections, .head _, noImport, by simp only [model.examples, List.mem_cons, true_or, or_true],
    _, .head _, fun _ h => absurd h List.not_mem_nil⟩

end Models.GoGrpcConn
