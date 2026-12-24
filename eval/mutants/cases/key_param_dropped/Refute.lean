import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Mitos.Refute
open Mitos Mitos.Rules Mitos.Rules.Examples Mitos.Impl.Rules

/-- The case leaves the plain answer alone. -/
example : Impl.Rules.resolve Go.table small .dependency = [good] := by
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

def fs : Scan := { placed := [call 0, client, connection, workload 12 "prod" "shop" "shop.go", binding 14 "prod" "north"] }

theorem resolve_sound : ¬ Sound Impl.Rules.resolve := by
  intro h
  have := h.at (.destination "prod") trace_ok (S := fs) (by decide)
  revert this
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

theorem resolve_complete : ¬ Complete Impl.Rules.resolve := by
  intro h
  have := h.at (.destination "prod") trace_ok (S := fs) (by decide)
  revert this
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

end Mitos.Refute
