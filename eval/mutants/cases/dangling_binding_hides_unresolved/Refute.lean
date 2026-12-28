import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Mitos.Refute
open Mitos Mitos.Rules Mitos.Rules.Examples Mitos.Impl.Rules

/-- The case leaves the plain answer alone. -/
example : Impl.Rules.resolve Go.table small .dependency = [good] := by
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

def fs : Scan := { placed := [needDb, bindDb 1 "deploy"] }

example : answersOf chainTable fs .dependency needDb = [] := by decide

theorem resolve_subjects_exact : ¬ SubjectsExact Impl.Rules.resolve := by
  intro h
  have := h chainTable fs .dependency chainTable_ok (by decide)
  revert this
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

theorem resolve_unresolved_exact : ¬ UnresolvedExact Impl.Rules.resolve := by
  intro h
  have := h chainTable fs .dependency chainTable_ok (by decide) 0
  revert this
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

theorem resolve_total : ¬ Total Impl.Rules.resolve := by
  intro h
  have := h chainTable fs .dependency chainTable_ok (by decide) needDb (by decide) (by decide)
  revert this
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

end Mitos.Refute
