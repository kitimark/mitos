import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Mitos.Refute
open Mitos Mitos.Rules Mitos.Rules.Examples Mitos.Impl.Rules

/-- The case leaves the plain answer alone. -/
example : Impl.Rules.resolve Go.table small .dependency = [good] := by
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

def fs : Scan := { placed := [needDb, bindDb 1 "deploy", orders] }

theorem resolve_assumptions_exact : ¬ AssumptionsExact Impl.Rules.resolve := by
  intro h
  have := h.at .dependency chainTable_ok (S := fs) (by decide)
  revert this
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

theorem resolve_retract_exact : ¬ RetractExact Impl.Rules.resolve := by
  intro h
  have := h chainTable fs .dependency chainTable_ok (by decide) (bindDb 1 "deploy").origin ⟨"chain.bound", [], [0, 1, 2]⟩
  revert this
  simp only [keys, Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

end Mitos.Refute
