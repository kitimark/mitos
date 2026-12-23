module

public import Mitos.Core
public import Models.ProtoRpc
public import Models.ProtoRpc.Examples

@[expose] public section

namespace Models.ProtoRpc

open Models.GoLex Models.GoPattern

theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  simp only [model.examples, List.forall_mem_cons]
  refine ⟨
    exact_of_entries (g := twoServices)
      [.rpc (some (27, "a.b.v1".toList)) (43, "S".toList) (53, "Get".toList),
        .rpc (some (27, "a.b.v1".toList)) (43, "S".toList) (114, "Watch".toList),
        .rpc (some (27, "a.b.v1".toList)) (190, "T".toList) (198, "Get".toList)] rfl ?_,
    exact_of_entries (g := noPackage)
      [.rpc none (8, "S".toList) (16, "Get".toList),
        .rpc none (46, "T".toList) (54, "Put".toList)] rfl ?_,
    exact_of_entries (g := packageAtTheEnd)
      [.rpc (some (46, "a".toList)) (8, "S".toList) (16, "Get".toList)] rfl ?_,
    exact_of_entries (g := spacedPackage)
      [.gap (31, "Get".toList),
        .gap (55, "Put".toList)] rfl ?_,
    exact_of_entries (g := commentInPackage)
      [.gap (36, "Get".toList)] rfl ?_,
    exact_of_entries (g := twoPackages)
      [.gap (38, "Get".toList)] rfl ?_,
    exact_of_entries (g := keywordsAsNames)
      [.rpc (some (8, "rpc.package".toList)) (106, "service".toList) (120, "rpc".toList)] rfl ?_,
    exact_of_entries (g := hidden)
      [.rpc (some (41, "a".toList)) (110, "S".toList) (143, "Get".toList)] rfl ?_,
    exact_of_entries (g := packageField)
      [.rpc (some (43, "a".toList)) (54, "S".toList) (62, "Get".toList)] rfl ?_,
    exact_of_entries (g := otherSpaces)
      [.rpc (some (8, "a".toList)) (19, "S".toList) (27, "Get".toList)] rfl ?_,
    exact_of_entries (g := notInAService) [] rfl ?_,
    exact_of_entries (g := noService) [] rfl ?_,
    fun _ h => absurd h List.not_mem_nil⟩
  -- Expose the source as characters before kernel reduction, which decodes its UTF-8 once.
  all_goals
    simp only [twoServices, noPackage, packageAtTheEnd, spacedPackage, commentInPackage, twoPackages,
      keywordsAsNames, hidden, packageField, otherSpaces, notInAService, noService]
    repeat rw [String.toList_ofList]
    decide +kernel

theorem declares_meant (p s m : Place) {key : String}
    (h : key = String.ofList (("/" ++ p.2 ++ "." ++ s.2 ++ "/" ++ m.2).toList)) :
    (declares p s m key).Meant types :=
  ⟨congrArg some (congrArg (Mitos.Identity.mk "grpc-method") (by
    rw [h]; simp [Place.field, String.toList_append])), rfl⟩

theorem declaresBare_meant (s m : Place) {key : String}
    (h : key = String.ofList (("/" ++ s.2 ++ "/" ++ m.2).toList)) :
    (declaresBare s m key).Meant types :=
  ⟨congrArg some (congrArg (Mitos.Identity.mk "grpc-method") (by
    rw [h]; simp [Place.field, String.toList_append])), rfl⟩

theorem misses_meant (m : Place) : (misses m).Meant types := ⟨rfl, rfl⟩

/-- Two occurrences in one golden file that take the field `n` from two places. -/
theorem grouped_of_starts {t : Mitos.ObsType} {sh : Mitos.Shape} {n : String} {g : Mitos.GoldenFile}
    {a b : Mitos.Observation} (hg : g ∈ model.examples.golden) (ha : a ∈ g.observations)
    (hb : b ∈ g.observations) (hat : a.type = t.name) (hbt : b.type = t.name)
    (han : a.names = sh.fields) (hbn : b.names = sh.fields)
    (h : (a.field? n).map (·.span.start) ≠ (b.field? n).map (·.span.start)) :
    Mitos.Grouped model model.examples t sh n :=
  .inl ⟨g, hg, a, ha, b, hb, fun e => h (by rw [e]), hat, hbt, han, hbn, .inl fun e => h (by
    simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map (·.start)) e)⟩

theorem model.adequate : model.Adequate model.examples where
  typesOk := by decide
  exact := exact
  meant := by
    simp only [model.examples, List.forall_mem_cons, twoServices, noPackage, packageAtTheEnd,
      spacedPackage, commentInPackage, twoPackages, keywordsAsNames, hidden, packageField,
      otherSpaces, notInAService, noService, model, misses_meant, List.not_mem_nil, false_implies,
      implies_true, and_true, true_and]
    exact ⟨⟨declares_meant _ _ _ rfl, declares_meant _ _ _ rfl, declares_meant _ _ _ rfl⟩,
      ⟨declaresBare_meant _ _ rfl, declaresBare_meant _ _ rfl⟩, declares_meant _ _ _ rfl,
      declares_meant _ _ _ rfl, declares_meant _ _ _ rfl, declares_meant _ _ _ rfl,
      declares_meant _ _ _ rfl⟩
  read := by
    intro g hg o ho
    obtain ⟨e, he, rfl⟩ := (exact g hg o).2 ho
    exact states_read he
  conforms := by
    rintro s o ⟨e, -, rfl⟩
    exact conforms e
  siteUnique := by
    rintro s a b ⟨e, he, rfl⟩ ⟨e', he', rfl⟩ - h
    simp only [model, site_observation, Option.map_some, Option.some.injEq] at h
    rw [states_unique he he' h]
  shown := by
    intro t ht sh hsh
    simp only [model, types, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
    · rcases hsh with rfl | rfl
      · exact ⟨twoServices, .head _, _, .head _, rfl, rfl⟩
      · exact ⟨noPackage, .tail _ (.head _), _, .head _, rfl, rfl⟩
    · cases hsh
      exact ⟨spacedPackage, .tail _ (.tail _ (.tail _ (.head _))), _, .head _, rfl, rfl⟩
  grouped := by
    intro t ht sh hsh n hn hne
    simp only [model, types, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
    · rcases hsh with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      · rcases hn with rfl | rfl | rfl
        · refine .inl ⟨twoServices, .head _, _, .head _, _, .tail _ (.head _), fun h => absurd
            (congrArg (fun o => ((o.field? "method").map (·.span.start)).getD 0) h)
            (by decide : (53 : Nat) ≠ 114), rfl, rfl, rfl, rfl, .inr ?_⟩
          rintro s _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hxt hyt - -
          rw [states_package hx hxt, states_package hy hyt]
        · exact grouped_of_starts (g := twoServices) (.head _) (.head _) (.tail _ (.tail _ (.head _)))
            rfl rfl rfl rfl (by decide : some 43 ≠ some 190)
        · exact absurd rfl hne
      · rcases hn with rfl | rfl
        · exact grouped_of_starts (g := noPackage) (.tail _ (.head _)) (.head _) (.tail _ (.head _))
            rfl rfl rfl rfl (by decide : some 8 ≠ some 46)
        · exact absurd rfl hne
    · cases hsh
      exact absurd (List.mem_singleton.1 hn) hne
  told_apart := ⟨twoServices, .head _, noService, by simp only [model.examples, List.mem_cons,
    true_or, or_true], _, .head _, fun _ h => absurd h List.not_mem_nil⟩

end Models.ProtoRpc
