module

public import Mitos.Core
public import Models.FieldGrouping
public import Models.GoldenExact
public import Models.GhaUses
public import Models.GhaUses.Examples

@[expose] public section

/-!
# Adequacy of the GhaUses model

The model agrees exactly with its golden files: each golden file's observations are the model's
entries at the spans the golden file lists.
-/

namespace Models.GhaUses

theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations :=
  exact_of_computed observations (fun _ _ => holds_iff)
    (by
      repeat' refine List.forall_mem_cons.2 ⟨?_, ?_⟩
      all_goals decide +kernel)

theorem model.adequate : model.Adequate model.examples where
  typesOk := by decide
  exact := exact
  meant := by decide +kernel
  read := fun g hg o ho => observations_read (holds_iff.1 ((exact g hg o).2 ho))
  conforms := by
    rintro s o ⟨e, -, rfl⟩
    exact conforms e
  siteUnique := by
    rintro s a b ⟨e, he, rfl⟩ ⟨e', he', rfl⟩ - h
    simp only [model, site_observation, Option.map_some, Option.some.injEq] at h
    rw [entries_unique (reads_iff.1 he) (reads_iff.1 he') h]
  shown := by decide +kernel
  grouped := grouped_of_golden (by decide +kernel)
  told_apart := by decide +kernel

end Models.GhaUses
