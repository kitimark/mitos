module

public import Mitos.Core
public import Models.FieldGrouping
public import Models.GoldenExact
public import Models.GoGrpcServer
public import Models.GoGrpcServer.Examples

@[expose] public section

namespace Models.GoGrpcServer

open Models.GoLex

theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations :=
  exact_of_computed
    (fun s => ((List.range (tokens s.toList).length).flatMap (entriesAt (tokens s.toList))).map
      Entry.observation)
    (fun s o => by
      simp only [model, States, List.mem_map, List.mem_flatMap, List.mem_range, eq_comm])
    (by
      repeat' refine List.forall_mem_cons.2 ⟨?_, ?_⟩
      all_goals decide +kernel)

/-- A file has one package. -/
theorem grouped_package {g : Mitos.GoldenFile} {a b : Mitos.Observation}
    (hg : g ∈ model.examples.golden) (ha : a ∈ g.observations) (hb : b ∈ g.observations)
    (hne : a ≠ b) (hat : a.type = "go.method") (hbt : b.type = "go.method")
    (han : a.names = ["package", "type", "method"]) (hbn : b.names = ["package", "type", "method"]) :
    Mitos.Grouped model model.examples types[4] types[4].shapes[0] "package" := by
  refine .inl ⟨g, hg, a, ha, b, hb, hne, hat, hbt, han, hbn, .inr ?_⟩
  rintro s _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hxt hyt - -
  rw [states_package hx hxt, states_package hy hyt]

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
    rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
    · rcases hsh with rfl | rfl
      · have at' {n : String} := grouped_of_starts (M := model) (ex := model.examples)
          (t := types[0]) (sh := types[0].shapes[0])
          (n := n) (g := twoServers) (.head _) (.head _) (.tail _ (.tail _ (.head _))) rfl rfl rfl rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact at' (by decide : some 23 ≠ some 51)
        · exact absurd rfl hne
      · exact absurd (List.mem_singleton.1 hn) hne
    · cases hsh
      exact absurd (List.mem_singleton.1 hn) hne
    · rcases hsh with rfl | rfl
      · have at' {n : String} := grouped_of_starts (M := model) (ex := model.examples)
          (t := types[2]) (sh := types[2].shapes[0])
          (n := n) (g := twoServers) (.head _) (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) rfl rfl rfl rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact absurd rfl hne
        · exact at' (by decide : some 45 ≠ some 72)
      · have at' {n : String} := grouped_of_starts (M := model) (ex := model.examples)
          (t := types[2]) (sh := types[2].shapes[1])
          (n := n) (g := otherPackages) (.tail _ (.head _)) (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) rfl rfl rfl rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact at' (by decide : some 43 ≠ some 70)
        · exact at' (by decide : some 45 ≠ some 72)
    · cases hsh
      exact absurd (List.mem_singleton.1 hn) hne
    · cases hsh
      have at' {n : String} := grouped_of_starts (M := model) (ex := model.examples)
        (t := types[4]) (sh := types[4].shapes[0])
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
  told_apart := by decide +kernel

end Models.GoGrpcServer
