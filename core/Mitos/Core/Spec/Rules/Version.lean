module

public import Mitos.Core.Spec.Rules.Go
public import Mitos.Core.Spec.Rules.LeanImport
public import Mitos.Core.Spec.Rules.Source

@[expose] public section

/-!
# The version of the rules

A new rule can ask for a kind of observation that an older scan never collected, and nothing in that
scan would say so. So a snapshot names the version it was made for, and a reader refuses another.

**Raise `version` with every change to a rule.** The lists below are a reminder, and no proof that a
change was seen. They hold the rows of each table for the questions of `questions` and the contexts of
`contexts`, so a change to one of those rows fails here, next to the number. Review has to see the rest:
a change inside a condition (`near`, `ok`, `gapNear`, `gapOk`, `join`, `asks` or `value`), what the rules
of a trace are given beside the observations (`Respond.Trace.reviewed` and `Grpc.Inputs.withLines`), and
a row that only another environment or another context gives.
-/

namespace Mitos.Rules

def version : Nat := 2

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
  roles  : Option (List Role) := none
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

def stepRow (st : Step) : StepRow := ⟨st.types, st.gaps, st.waived, st.roles⟩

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

/-! ## Version 2 -/

theorem goTable : version = 2 ∧ Go.table.gapTypes = [] ∧ questions.map (row Go.table) =
    [{ rules := [⟨"go.require", [], [{ types := ["go.requirement"] }, { types := ["go.module"] }]⟩,
        ⟨"go.import-root", [], [{ types := ["go.import"] }, { types := ["go.module"] }]⟩] },
      {}, {}, {}, {}, {}, {}, {}, {}] := by decide

theorem leanImportTable : version = 2 ∧
    (LeanImport.table contexts).gapTypes = ["lean.header-invalid", "lean.header-unsupported"] ∧
    questions.map (row (LeanImport.table contexts)) =
      let lib (context package name : String) : RuleRow :=
        ⟨"lean.import", [context, package, name], [{ types := ["lean.import"] }]⟩
      let debts : List DebtRow := [⟨[{ types := ["lean.import"] }], []⟩]
      [{}, {}, {}, {}, {}, {}, {}, { rules := [lib "c" "p" "L", lib "c" "q" "M"], debts },
        { rules := [lib "d" "p" "L"], debts }] := by decide

/-- The steps of a trace, by what they take. Each waives the gap types that it does not name. -/
theorem traceTable : version = 2 ∧ (Source.table { mods := [] }).gapTypes = Grpc.gapTypes ∧
    questions.map (row (Source.table { mods := [] })) =
      let step (types : List String) (gaps : List String := []) (roles : Option (List Role) := none) :
          StepRow := ⟨types, gaps, Grpc.gapTypes.filter (!gaps.contains ·), roles⟩
      let call := step ["grpc.client-call"]
      let anyCall := step ["grpc.client-call", "grpc.raw-call"]
      let line := step ["go.module", "go.requirement", "go.replace"]
      let link := [step ["go.import"], line, step ["go.module"]]
      let stub := step ["grpc.stub-method"] ["grpc.stub-gap"]
      let rpc := step ["proto.rpc"] ["proto.rpc-gap"]
      let reg := step ["grpc.registration"] ["grpc.registration-gap"] (some [.source])
      let service := step ["grpc.stub-service"]
      let handler := step ["grpc.handler"] ["grpc.handler-gap"]
      let method := step ["go.method"] [] (some [.source, .generated])
      let conn := step ["grpc.connection"] ["grpc.connection-gap"]
      let program := [step ["go.main"], step ["go.module"]]
      let place := step ["deploy.workload"] ["deploy.binding-gap"]
      let bind := step ["deploy.binding"] ["deploy.binding-gap"]
      -- A name has its type in the package of the file, or in one that the file imports.
      let near := [service, stub]
      let far := link ++ near
      let op := call :: link ++ [stub]
      let regDebt : DebtRow := ⟨op ++ [reg], [near, [service], far, link ++ [service]]⟩
      let handled := [[handler, method], handler :: link ++ [method]]
      let defDebts : List DebtRow :=
        [⟨op ++ [reg] ++ near, handled⟩, ⟨op ++ [reg] ++ far, handled⟩]
      let reach := conn :: program ++ [place, bind]
      let server := link ++ [stub, reg]
      let served := [server ++ near ++ program, server ++ far ++ program]
      let ends := [("unqualified", near), ("qualified", far)]
      let last := [("unqualified", [handler, method]), ("qualified", handler :: link ++ [method])]
      [{},
        { rules := [⟨"trace.operation", [], op⟩], restsOn := [.contract] },
        { rules := [⟨"trace.contract", [], op ++ [rpc]⟩], debts := [⟨op, [[rpc]]⟩] },
        { rules := ends.map fun (v, e) => ⟨"trace.registrations", [v], op ++ [reg] ++ e⟩
          debts := [regDebt], restsOn := [.operation, .contract] },
        { rules := ends.flatMap fun (v, e) => last.map fun (w, l) =>
            ⟨"trace.definitions", [v, w], op ++ [reg] ++ e ++ l⟩
          debts := regDebt :: defDebts, restsOn := [.operation, .contract] },
        { rules := [⟨"trace.destination", ["e"], anyCall :: reach⟩]
          debts := [⟨anyCall :: conn :: program ++ [place], [[bind]]⟩,
            ⟨anyCall :: conn :: program ++ [bind], [[step ["deploy.workload"]]]⟩,
            ⟨anyCall :: conn :: program ++ [place, place], []⟩] },
        { rules := ends.flatMap fun (v, e) => last.map fun (w, l) =>
            ⟨"trace.source", ["e", v, w], call :: reach ++ [place] ++ server ++ e ++ program ++ l⟩
          debts := regDebt :: defDebts ++ [⟨call :: reach, [[place]]⟩, ⟨call :: reach ++ [place], served⟩,
            ⟨op ++ [reg] ++ near, [program]⟩, ⟨op ++ [reg] ++ far, [program]⟩]
          restsOn := [.operation, .contract, .destination "e"] },
        {}, {}] := by decide +kernel

end Version

end Mitos.Rules
