import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Mitos.Refute
open Mitos Mitos.Rules Mitos.Rules.Examples Mitos.Impl.Rules

theorem resolve_subjects_exact : ¬ SubjectsExact Impl.Rules.resolve := by
  intro h
  have := h Go.table small .dependency Go.table_ok (by decide)
  revert this
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

theorem resolve_total : ¬ Total Impl.Rules.resolve := by
  intro h
  have := h Go.table small .dependency Go.table_ok (by decide) need (by decide) (by decide)
  revert this
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

/-- The first subject has no provider. -/
def other : Run.Placed :=
  { need with id := 7, origin := .humanDeclaredOutsideSource "d", ident := some ⟨"go-module", "x/other"⟩ }

def gs : Scan := { placed := [other, need, sdk] }

theorem resolve_retract_exact : ¬ RetractExact Impl.Rules.resolve := by
  intro h
  have := h Go.table gs .dependency Go.table_ok (by decide) other.origin answer.key
  revert this
  simp only [keys, Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

end Mitos.Refute
