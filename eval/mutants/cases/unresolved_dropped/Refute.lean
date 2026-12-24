import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Mitos.Refute
open Mitos Mitos.Rules Mitos.Rules.Examples Mitos.Impl.Rules

def fs : Scan := { placed := [needDb] }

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
