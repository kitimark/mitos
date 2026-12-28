import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

open Mitos Mitos.Rules Mitos.Rules.Examples

def Mitos.Impl.Rules.resolve : Rules.Resolver :=
  always { good with answers := [{ answer with key.support := [4, 0] }] }

/-- The other hole of that module. -/
def Mitos.Impl.Rules.edges : Table → Scan → List Edge := fun _ _ => []

theorem Mitos.Refute.resolve_sound : ¬ Sound Impl.Rules.resolve := backwards_not_sound
