module

public import Mitos.Core.Spec.Rules

@[expose] public section

/-!
# The dependency rules that ship

A requirement of a `go.mod` depends on each module that declares its path, and an import on each
module whose path is the import's own text. Other imports, reads of the environment and workflow
steps are asked about and have no rule, so they stay visible and unresolved.
-/

namespace Mitos.Rules.Go

open Run (Placed)

/-- An import path read as a module path. The two kinds stay distinct everywhere else. -/
def asModule (c : List Placed) : Option Identity := do
  let i ← (← c.head?).ident
  pure ⟨"go-module", i.key⟩

def require : Rule where
  name  := "go.require"
  steps := [{ types := ["go.requirement"] },
    { types := ["go.module"], join := some fun c => c.head?.bind (·.ident) }]
  value := lastOccurrence

def importRoot : Rule where
  name  := "go.import-root"
  steps := [{ types := ["go.import"] }, { types := ["go.module"], join := some asModule }]
  value := lastOccurrence

def table : Table where
  rules | .dependency => [require, importRoot] | _ => []
  asks
    | .dependency, p => p.ident.isSome && !p.gap &&
        ["go.requirement", "go.import", "go.env-read", "gha.uses"].contains p.obs.type
    | _, _ => false

theorem table_ok : table.Ok where
  rule_unique q := by cases q <;> simp [table, require, importRoot]
  rule_question q q' r hr r' hr' _ _ := by
    cases q <;> cases q' <;> simp_all [table]
  rests_trans := by simp [table]
  rests_irrefl := by simp [table]
  gaps_named := by simp [table]
  roles_right q := by cases q <;> simp [Table.paths, table, require, importRoot]
  dependency_ident s h := by simp only [table, Bool.and_eq_true] at h; exact h.1.1
  dependency_value r hr := by
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, by decide⟩

end Mitos.Rules.Go
