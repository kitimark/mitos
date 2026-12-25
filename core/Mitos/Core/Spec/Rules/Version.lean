module

public import Mitos.Core.Spec.Rules.Go
public import Mitos.Core.Spec.Rules.LeanImport

@[expose] public section

/-!
# The version of the rules

A new rule can ask for a kind of observation that an older scan never collected, and nothing in that
scan would say so. So a snapshot names the version it was made for, and a reader refuses another.

**Raise `version` with every change to a rule.** The lists below are a reminder, and no proof that a
change was seen. They hold the rows of each table for the questions of `questions` and the contexts of
`contexts`, so a change to one of those rows fails here, next to the number. Review has to see the rest:
a change inside a condition (`near`, `ok`, `gapNear`, `gapOk`, `join`, `asks` or `value`), and a row that only
another environment or another context gives.
-/

namespace Mitos.Rules

def version : Nat := 1

namespace Version

/-- A question of each form, and one for each of `contexts`. A new form of question fails `questions_all`. -/
def questions : List Question :=
  [.dependency, .operation, .contract, .registrations, .definitions, .destination "e", .source "e",
    .provider "c", .provider "d"]

theorem questions_all (q : Question) : ∃ r ∈ questions, r.ctorIdx = q.ctorIdx := by
  cases q <;> simp [questions, Question.ctorIdx]

structure StepRow where
  types  : List String
  gaps   : List String := []
  waived : List String := []
  deriving DecidableEq

structure RuleRow where
  name  : String
  param : List String
  steps : List StepRow
  deriving DecidableEq

structure DebtRow where
  upto : List StepRow
  ways : List (List StepRow)
  deriving DecidableEq

/-- What a table shows of one question. -/
structure Row where
  rules   : List RuleRow := []
  debts   : List DebtRow := []
  restsOn : List Question := []
  deriving DecidableEq

def stepRow (st : Step) : StepRow := ⟨st.types, st.gaps, st.waived⟩

def row (T : Table) (q : Question) : Row where
  rules := (T.rules q).map fun r => ⟨r.name, r.param, r.steps.map stepRow⟩
  debts := (T.debts q).map fun d => ⟨d.upto.map stepRow, d.ways.map (·.map stepRow)⟩
  restsOn := T.restsOn q

/-- For the table that depends on contexts: one that is complete, with two libraries and an executable,
and one that is not, with a Lake file that is a program and one that was not read. -/
def contexts : List LeanProvider.Context :=
  let lib (package name : String) : LeanProvider.Target :=
    ⟨package, name, ⟨"r", []⟩, .lib [[name]] [.one [name]]⟩
  [{ name := "c", complete := true, files := []
     packages := [⟨"p", .toml, [lib "p" "L", ⟨"p", "x", ⟨"r", []⟩, .exe ["Main"]⟩], ["q"]⟩,
       ⟨"q", .toml, [lib "q" "M"], []⟩] },
    { name := "d", complete := false, files := []
      packages := [⟨"p", .code, [lib "p" "L"], []⟩, ⟨"q", .unexamined, [], []⟩] }]

/-! ## Version 1 -/

theorem goTable : version = 1 ∧ Go.table.gapTypes = [] ∧ questions.map (row Go.table) =
    [{ rules := [⟨"go.require", [], [{ types := ["go.requirement"] }, { types := ["go.module"] }]⟩,
        ⟨"go.import-root", [], [{ types := ["go.import"] }, { types := ["go.module"] }]⟩] },
      {}, {}, {}, {}, {}, {}, {}, {}] := by decide

theorem leanImportTable : version = 1 ∧
    (LeanImport.table contexts).gapTypes = ["lean.header-invalid", "lean.header-unsupported"] ∧
    questions.map (row (LeanImport.table contexts)) =
      let lib (context package name : String) : RuleRow :=
        ⟨"lean.import", [context, package, name], [{ types := ["lean.import"] }]⟩
      let debts : List DebtRow := [⟨[{ types := ["lean.import"] }], []⟩]
      [{}, {}, {}, {}, {}, {}, {}, { rules := [lib "c" "p" "L", lib "c" "q" "M"], debts },
        { rules := [lib "d" "p" "L"], debts }] := by decide

end Version

end Mitos.Rules
