module

public import Mitos.Core
public import Models.ToyRequire
public import Models.ToyRequire.Examples

@[expose] public section

namespace Models.ToyRequire

theorem commentedOutLine_not_exact :
    ¬ ∀ o, model.Holds commentedOutLine.file o ↔ o ∈ commentedOutLine.observations := fun h =>
  List.not_mem_nil ((h commentedOutRequirement).1
    (show commentedOutRequirement ∈ observationsOf commentedOutLine.file by decide))

theorem model.adequate : model.Adequate model.examples := by
  sorry

end Models.ToyRequire
