module

public import Mitos.Core
public import Models.FieldGrouping
public import Models.GoldenExact
public import Models.GoGrpcStub
public import Models.GoGrpcStub.Examples

@[expose] public section

namespace Models.GoGrpcStub

open Models.GoLex Models.GoPattern

theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations :=
  exact_of_computed
    (fun s => ((List.range (tokens s.toList).length).filterMap (entryAt (tokens s.toList))).map
      Entry.observation)
    (fun s o => by
      simp only [model, States, List.mem_map, List.mem_filterMap, List.mem_range, eq_comm])
    (by
      repeat' refine List.forall_mem_cons.2 ⟨?_, ?_⟩
      all_goals decide +kernel)

/-- A file has one package. -/
theorem grouped_package (t : Mitos.ObsType) (sh : Mitos.Shape) {g : Mitos.GoldenFile}
    {a b : Mitos.Observation} (hg : g ∈ model.examples.golden) (ha : a ∈ g.observations)
    (hb : b ∈ g.observations) (hne : a ≠ b) (hat : a.type = t.name) (hbt : b.type = t.name)
    (han : a.names = sh.fields) (hbn : b.names = sh.fields) :
    Mitos.Grouped model model.examples t sh "package" := by
  refine .inl ⟨g, hg, a, ha, b, hb, hne, hat, hbt, han, hbn, .inr ?_⟩
  rintro s _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ - - - -
  rw [states_package hx, states_package hy]

set_option maxRecDepth 4000 in
theorem model.adequate : model.Adequate model.examples where
  typesOk := by decide
  exact := exact
  meant := by decide +kernel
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
  shown := by decide +kernel
  grouped := by
    intro t ht sh hsh n hn hne
    simp only [model, types, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
    · rcases hsh with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      · have at' {n : String} := grouped_of_starts (M := model) (ex := model.examples)
          (t := types[0]) (sh := types[0].shapes[0]) (n := n)
          (g := literalNames) (.tail _ (.head _)) (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
        rcases hn with rfl | rfl | rfl | rfl | rfl
        · exact grouped_package _ _ (g := literalNames) (.tail _ (.head _)) (.head _)
            (.tail _ (.head _)) (fun h => absurd (congrArg (fun o => ((o.field? "method").map
              (·.span.start)).getD 0) h) (by decide : (107 : Nat) ≠ 294)) rfl rfl rfl rfl
        · exact at' (by decide : some 16 ≠ some 203)
        · exact at' (by decide : some 98 ≠ some 285)
        · exact absurd rfl hne
        · exact at' (by decide : some 173 ≠ some 388)
      · have at' {n : String} := grouped_of_starts (M := model) (ex := model.examples)
          (t := types[0]) (sh := types[0].shapes[1]) (n := n)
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
      have at' {n : String} := grouped_of_starts (M := model) (ex := model.examples)
        (t := types[1]) (sh := types[1].shapes[0]) (n := n)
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
      have at' {n : String} := grouped_of_starts (M := model) (ex := model.examples)
        (t := types[2]) (sh := types[2].shapes[0]) (n := n)
        (g := services) (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.tail _ (.head _))
        rfl rfl rfl rfl
      rcases hn with rfl | rfl | rfl | rfl
      · exact grouped_package _ _ (g := services) (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
          (.tail _ (.head _)) (fun h => absurd (congrArg (fun o => ((o.field? "register").map
            (·.span.start)).getD 0) h) (by decide : (16 : Nat) ≠ 119)) rfl rfl rfl rfl
      · exact absurd rfl hne
      · exact at' (by decide : some 92 ≠ some 186)
      · exact at' (by decide : some 262 ≠ some 327)
  told_apart := by decide +kernel

end Models.GoGrpcStub
