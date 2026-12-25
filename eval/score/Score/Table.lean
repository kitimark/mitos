module

public import Mitos.Core.Spec.Rules.Go
public import Mitos.Core.Spec.Rules.Examples

@[expose] public section

/-!
The rules that the fixtures are scored with: those that ship, and three that only tests have. A toy
requirement depends on the declaration of its name, and a `CHAIN` file's need reaches its provider
directly or through a binding.
-/

namespace Score

open Mitos Rules

def toyRequire : Rule where
  name  := "toy.require"
  steps := [{ types := ["toy.requirement"] },
    { types := ["toy.provision"], join := some fun c => c.head?.bind (·.ident) }]
  value := lastOccurrence

def table : Table where
  rules
    | .dependency => Go.table.rules .dependency ++ [toyRequire, Examples.direct, Examples.bound]
    | _ => []
  asks
    | .dependency, p => Go.table.asks .dependency p ||
        (p.ident.isSome && !p.gap && ["toy.requirement", "env.need"].contains p.obs.type)
    | _, _ => false

theorem table_ok : table.Ok where
  rule_unique q := by
    cases q <;> simp [table, Go.table, Go.require, Go.importRoot, toyRequire, Examples.direct,
      Examples.bound]
  rule_question q q' r hr r' hr' _ _ := by cases q <;> cases q' <;> simp_all [table]
  rests_trans := by simp [table]
  rests_irrefl := by simp [table]
  gaps_named := by simp [table]
  roles_right q := by
    cases q <;> simp [Table.paths, table, Go.table, Go.require, Go.importRoot, toyRequire, Examples.direct,
      Examples.bound]
  dependency_ident s h := by
    simp only [table, Go.table, Bool.or_eq_true, Bool.and_eq_true] at h
    exact h.elim (·.1.1) (·.1.1)
  dependency_value r hr := by
    rcases List.mem_append.1 hr with hr | hr
    · exact Go.table_ok.dependency_value r hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩

/-- Whether some rule's chain can end at `p`, by its type. -/
def isProvision (p : Run.Placed) : Bool :=
  (table.rules .dependency).any (·.steps.getLast?.any (·.types.contains p.obs.type))

/-- Whether `p` can stand between the ends of some rule's chain, by its type. -/
def isBinding (p : Run.Placed) : Bool :=
  (table.rules .dependency).any (·.steps.tail.dropLast.any (·.types.contains p.obs.type))

theorem isProvision_iff {p : Run.Placed} :
    isProvision p = true ↔ p.obs.type ∈ ["go.module", "toy.provision", "env.have", "svc.have"] := by
  simp [isProvision, table, Go.table, Go.require, Go.importRoot, toyRequire, Examples.direct,
    Examples.bound]

theorem isBinding_iff {p : Run.Placed} : isBinding p = true ↔ p.obs.type ∈ ["env.bind"] := by
  simp [isBinding, table, Go.table, Go.require, Go.importRoot, toyRequire, Examples.direct,
    Examples.bound]

end Score
