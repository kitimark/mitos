module

public import Mitos.Core
public import Models.FieldGrouping
public import Models.GoldenExact
public import Models.GoEnv
public import Models.GoEnv.Examples

@[expose] public section

namespace Models.GoEnv

open Models.GoLex

theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations :=
  exact_of_computed
    (fun s => ((List.range (tokens s.toList).length).filterMap fun m =>
      if EnvCall (tokens s.toList) m then (tokens s.toList)[m + 2]?.bind Token.path? else none).map
        observation)
    (fun s o => by
      simp only [model, Reads, List.mem_map, List.mem_filterMap, List.mem_range,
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
    obtain ⟨key, h, rfl⟩ := (exact g hg o).2 ho
    exact reads_read h
  conforms := by
    rintro s o ⟨key, -, rfl⟩
    exact conforms key
  siteUnique := by
    rintro s a b ⟨k, hk, rfl⟩ ⟨k', hk', rfl⟩ - h
    simp only [model, site_observation, Option.map_some, Option.some.injEq] at h
    rw [reads_unique hk hk' h]
  shown := by decide +kernel
  grouped := grouped_of_golden (by decide +kernel)
  told_apart := by decide +kernel

end Models.GoEnv
