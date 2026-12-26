module

public import Mitos.Core
public import Models.FieldGrouping
public import Models.GoldenExact
public import Models.GoImport
public import Models.GoImport.Examples

@[expose] public section

namespace Models.GoImport

open Models.GoLex Models.GoImportSection

theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations :=
  exact_of_computed
    (fun s => ((List.range (tokens s.toList).length).filterMap fun i =>
      if ImportPath (tokens s.toList) i then entryAt (tokens s.toList) i else none).map observation)
    (fun s o => by
      simp only [model, Imports, List.mem_map, List.mem_filterMap, List.mem_range,
        Option.ite_none_right_eq_some, eq_comm (a := o)])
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
    exact imports_read he
  conforms := by
    rintro s o ⟨e, -, rfl⟩
    exact conforms e
  siteUnique := by
    rintro s a b ⟨e, he, rfl⟩ ⟨e', he', rfl⟩ - h
    simp only [model, site_observation, Option.map_some, Option.some.injEq] at h
    rw [imports_unique he he' h]
  shown := by decide +kernel
  grouped := grouped_of_golden (by decide +kernel)
  told_apart := by decide +kernel

end Models.GoImport
