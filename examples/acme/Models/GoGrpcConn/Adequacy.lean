module

public import Mitos.Core
public import Models.FieldGrouping
public import Models.GoldenExact
public import Models.GoGrpcConn
public import Models.GoGrpcConn.Examples

@[expose] public section

namespace Models.GoGrpcConn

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
    rw [states_unique he he' (isMain_eq _ _ ht) h]
  shown := by decide +kernel
  grouped := grouped_of_golden (by decide +kernel)
  told_apart := by decide +kernel

end Models.GoGrpcConn
