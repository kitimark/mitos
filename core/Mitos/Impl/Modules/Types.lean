module

public import Mitos.Core.Spec.Modules
public import Mitos.Impl.Rules.LeanImport

@[expose] public section

/-! The types that the functions of `Mitos.Impl.Modules` use. They have a file of their own, because a
mutant case cannot edit a file that declares a type or derives an instance. -/

namespace Mitos.Impl.Modules

open Mitos.LeanProvider (Reason)
open Mitos.Modules (Gap Step)

deriving instance Hashable for Reason
deriving instance Hashable for Gap

/-- A function with what it looks up already built. A plain function would build it at every call. So
would a structure of one field, which Lean compiles as the field itself, and that is why there are two. -/
structure Ask (κ ν : Type) where
  get   : κ → ν
  built : Unit := ()

/-- What the search found so far. The newest route is first. -/
structure Found (α : Type) where
  routes : List (List (Step α)) := []
  count  : Nat := 0
  longer : Bool := false

end Mitos.Impl.Modules
