import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Mitos.Refute
open Mitos Mitos.Rules Mitos.Rules.Examples Mitos.Impl.Rules

/-- The case leaves the plain answer alone. -/
example : Impl.Rules.resolve Go.table small .dependency = [good] := by
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

/-- A provider of another service. -/
def fs : Scan := { placed := [needDb, bindDb 1 "deploy", orders, { orders with id := 3, ident := some ⟨"svc", "mail"⟩ }] }

example : answersOf chainTable fs .dependency needDb = [([0, 1, 2], .occurrence 2)] := by decide

theorem resolve_sound : ¬ Sound Impl.Rules.resolve := by
  intro h
  have := h.at .dependency chainTable_ok (S := fs) (by decide)
  revert this
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

end Mitos.Refute
