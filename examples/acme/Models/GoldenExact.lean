module

public import Mitos.Core

@[expose] public section

/-! How a model shows that it agrees with its golden files (`Mitos.Model.Adequate.exact`). -/

namespace Models

/-- A golden file is exact when it lists what `f` computes from it, where `f` gives the observations
that the model holds. The facts stand in the order in which `f` gives them, each once. Decide it for
one golden file at a time: one decision for all of them takes several times the memory. -/
theorem exact_of_computed {M : Mitos.Model} {ex : Mitos.ModelExamples}
    (f : String → List Mitos.Observation) (hf : ∀ s o, M.Holds s o ↔ o ∈ f s)
    (h : ∀ g ∈ ex.golden, g.observations = f g.file) :
    ∀ g ∈ ex.golden, ∀ o, M.Holds g.file o ↔ o ∈ g.observations :=
  fun g hg o => by rw [hf, h g hg]

end Models
