module

public import Mitos.Core
public import Models.ToyRequire
public import Models.ToyRequire.Examples

@[expose] public section

namespace Models.ToyRequire

theorem model.adequate : ∀ g ∈ model.examples.golden, ∀ o,
    model.Holds g.file o → o ∈ g.observations :=
  fun _ _ _ h => h.elim

end Models.ToyRequire
