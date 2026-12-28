import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Mitos.Refute
open Mitos Mitos.Rules Mitos.Rules.Examples Mitos.Impl.Rules

/-- The second step takes production code alone. -/
def sourceTable : Table where
  rules
    | .operation => [⟨"near", [], [{ types := ["call"] },
        { types := ["b"], ok := fun _ p => p.role == .source, roles := some [.source] }],
        fun _ => .operation "x"⟩]
    | _ => []
  asks
    | .operation, p => p.obs.type == "call"
    | _, _ => false

theorem source_ok : sourceTable.Ok where
  rule_unique q := by cases q <;> simp [sourceTable]
  rule_question q q' r hr r' hr' _ _ := by cases q <;> cases q' <;> simp_all [sourceTable]
  rests_trans := by simp [sourceTable]
  rests_irrefl := by simp [sourceTable]
  gaps_named := by simp [sourceTable]
  roles_right q := by
    cases q <;> simp [sourceTable, Table.paths]
    intro c p h
    simp [Step.takes, Step.gapped] at h
    exact h.2
  dependency_ident s h := by simp [sourceTable] at h
  dependency_value r hr := by simp [sourceTable] at hr

/-- One answer, and a test file that was not read. -/
def fs : Scan :=
  { placed := [call 0, obs 20 "shop" "shop.go" "b" []]
    skipped := [⟨"shop", some "shop_test.go", some ["b"], some .test⟩] }

theorem resolve_gaps_exact : ¬ GapsExact Impl.Rules.resolve := by
  intro h
  have := h.at .operation source_ok (S := fs) (by decide)
  revert this
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

theorem resolve_status_honest : ¬ StatusHonest Impl.Rules.resolve := by
  intro h
  have := h.at .operation source_ok (S := fs) (by decide)
  revert this
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

end Mitos.Refute
