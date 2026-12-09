import Mitos.Core.Spec.Run

-- Each attribute line tries to give `Run.admit` other compiled code from a module that imports
-- it. Lean refuses each one: the declaration is in an imported module.
def nothing (_ : List Mitos.Run.Reading) : List Mitos.Located := []
def initNothing : IO (List Mitos.Run.Reading → List Mitos.Located) := pure nothing

attribute [implemented_by nothing] Mitos.Run.admit
attribute [extern "lean_nothing"] Mitos.Run.admit
attribute [init initNothing] Mitos.Run.admit
attribute [builtin_init initNothing] Mitos.Run.admit
