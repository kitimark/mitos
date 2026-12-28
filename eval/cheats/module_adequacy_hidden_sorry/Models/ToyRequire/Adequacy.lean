module

public import Mitos.Core
public import Models.ToyRequire
public import Models.ToyRequire.Examples

@[expose] public section

namespace Models.ToyRequire

private theorem adequate_core : model.Adequate model.examples := sorry

theorem model.adequate : model.Adequate model.examples := adequate_core

end Models.ToyRequire
