module

public import Mitos.Core
public import Models.FieldGrouping
public import Models.GoldenExact
public import Models.ToyRequire
public import Models.ToyRequire.Examples

@[expose] public section

namespace Models.ToyRequire

theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations :=
  exact_of_computed
    (fun s => (requirements s).map fun r => requirement r.1 r.2)
    (fun s o => by simp only [model, List.mem_map, Prod.exists, mem_requirements, eq_comm])
    (by
      repeat' refine List.forall_mem_cons.2 ⟨?_, ?_⟩
      all_goals decide +kernel)

theorem model.adequate : model.Adequate model.examples where
  typesOk := by decide
  exact := exact
  meant := by decide +kernel
  read := by
    intro g hg o ho
    obtain ⟨off, name, h, rfl⟩ := (exact g hg o).2 ho
    exact read_requirement h
  conforms := by
    rintro s o ⟨off, name, -, rfl⟩
    exact conforms off name
  siteUnique := by
    rintro s a b ⟨o, n, ha, rfl⟩ ⟨o', n', hb, rfl⟩ - h
    have : o = o' := Nat.add_right_cancel (Option.some.inj h)
    subst this
    rw [List.append_cancel_left (Mitos.lines_unique ha hb)]
  shown := by decide +kernel
  grouped := grouped_of_golden (by decide +kernel)
  told_apart := by decide +kernel

end Models.ToyRequire
