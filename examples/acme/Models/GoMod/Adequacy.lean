module

public import Mitos.Core
public import Models.FieldGrouping
public import Models.GoldenExact
public import Models.GoMod
public import Models.GoMod.Examples

@[expose] public section

namespace Models.GoMod

theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations :=
  exact_of_computed observations (fun _ _ => .rfl)
    (by
      repeat' refine List.forall_mem_cons.2 ⟨?_, ?_⟩
      all_goals decide +kernel)

theorem model.adequate : model.Adequate model.examples where
  typesOk := by decide
  exact := exact
  meant := by decide +kernel
  read := fun g hg o ho => observations_read ((exact g hg o).2 ho)
  conforms := by
    intro s o ho
    obtain ⟨entry, -, rfl⟩ := List.mem_map.1 ho
    exact conforms entry
  siteUnique := by
    intro s a b ha hb _ h
    obtain ⟨a, ha', rfl⟩ := List.mem_map.1 (show a ∈ observations s from ha)
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (show b ∈ observations s from hb)
    simp only [model, site_observation, Option.map_some, Option.some.injEq] at h
    rw [entries_unique ha' hb' h]
  shown := by decide +kernel
  grouped := grouped_of_golden (by decide +kernel)
  told_apart := by decide +kernel

end Models.GoMod
