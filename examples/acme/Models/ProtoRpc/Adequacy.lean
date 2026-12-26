module

public import Mitos.Core
public import Models.FieldGrouping
public import Models.GoldenExact
public import Models.ProtoRpc
public import Models.ProtoRpc.Examples

@[expose] public section

namespace Models.ProtoRpc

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
    rintro s a b ⟨e, he, rfl⟩ ⟨e', he', rfl⟩ - h
    simp only [model, site_observation, Option.map_some, Option.some.injEq] at h
    rw [states_unique he he' h]
  shown := by decide +kernel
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
  told_apart := by decide +kernel

end Models.ProtoRpc
