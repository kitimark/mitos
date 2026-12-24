import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Mitos.Refute
open Mitos Mitos.Rules Mitos.Rules.Examples Mitos.Impl.Rules

/-- The case leaves the plain answer alone. -/
example : Impl.Rules.resolve Go.table small .dependency = [good] := by
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

/-- Only an AI says that the second registration is of another package. -/
def fs : Scan :=
  { placed := [call 0, client, clientImport, wire, rpc, reg 6 "north.go", regImport 7 "north.go", reg 8 "south.go",
      { obs 9 "srv" "south.go" "import" [("alias", "pb"), ("package", "other")] with origin := .ai "x" }] }

theorem resolve_unlinked_exact : ¬ UnlinkedExact Impl.Rules.resolve := by
  intro h
  have := h.at .registrations trace_ok (S := fs) (by decide)
  revert this
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

theorem resolve_status_honest : ¬ StatusHonest Impl.Rules.resolve := by
  intro h
  have := h.at .registrations trace_ok (S := fs) (by decide)
  revert this
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

end Mitos.Refute
