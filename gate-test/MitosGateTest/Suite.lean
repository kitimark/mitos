module

public import Lean.Attributes
public import Lean.Data.Json
public import Lean.Elab.Term
public import Lean.Util.Path
public import MitosGate.Util
public import Std.Sync.Mutex
public import Std.Sync.Semaphore
meta import Lean.Elab.Term

@[expose] public section

/-!
The shape of a `lake test` suite. A suite is one module under `gate-test/MitosGateTest/Suite/`, `tools/BenchTest/Suite/`, `tools/PRTest/Suite/` or, for `lake --dir eval/mutants test`, `eval/mutants/MutantsTest/Suite/`. Its
checks record results and print nothing, so suites can run in parallel and each gets its own log.
-/

namespace MitosGateTest

open Lean Elab Term in
/-- The module being elaborated. A suite names its module with it, so it cannot name another's. -/
elab "this_module%" : term => return toExpr (← getMainModule)

/-- A suite is named by its module. Its source file follows from the name (`SuiteId.path`), and
`mitos-gate suites verify --prefix lean-tests` reads the suites from those files. -/
abbrev SuiteId := Lean.Name

/-- The suite's source file, relative to the repository root. -/
def SuiteId.path (id : SuiteId) : String :=
  let base := if [`BenchTest, `PRTest].contains id.getRoot then "tools"
    else if id.getRoot == `MutantsTest then "eval/mutants" else "gate-test"
  (Lean.modToFilePath base id "lean").toString

/-- What the driver gives every suite. -/
structure Context where
  /-- The repository root. `lake test` runs the driver there. -/
  root : System.FilePath
  /-- The modules of the suites that the driver loaded (`MitosGateTest.Discover`), for
  `Suite.Reachability` and `Suite.Audits`. In a unit's view, those that the unit declares. -/
  discovered : List SuiteId
  /-- The environment that the driver imported to load the suites: `MitosGateTest.Main` with every
  suite module, at the private level, without extensions (`MitosGateTest.Discover.find`).
  `Suite.Audits` reads it. In a unit's view it holds only the modules that the unit declares. -/
  program : Option Lean.Environment := none
  /-- Held while a suite imports modules in the driver's process (`Context.importing`). The
  driver sets it; a context without it does not lock. -/
  imports : Option (Std.Mutex Unit) := none
  jobs : Nat := 1
  slots : Option Std.Semaphore := none

/-- Run `act`, which imports modules in the driver's process, while no other suite does. Lean's
`importModules` sets and clears flags of the whole process (`Lean.withImporting`), so an import
that ends in one suite clears the flag `enableInitializersExecution` set for an import another
suite is about to start, and that import fails. -/
def Context.importing (ctx : Context) (act : IO α) : IO α :=
  match ctx.imports with
  | some m => m.atomically act
  | none => act

def Context.withSlot [Monad m] [MonadLiftT BaseIO m] [MonadFinally m] (ctx : Context) (act : m α) :
    m α :=
  match ctx.slots with
  | none => act
  | some sem => do
    let p ← (sem.acquire : BaseIO _)
    discard <| (IO.wait p.result? : BaseIO _)
    try act finally (sem.release : BaseIO _)

def Context.lendSlot [Monad m] [MonadLiftT BaseIO m] [MonadFinally m] (ctx : Context) (act : m α) :
    m α :=
  match ctx.slots with
  | none => act
  | some sem => do
    (sem.release : BaseIO _)
    try act finally do
      let p ← (sem.acquire : BaseIO _)
      discard <| (IO.wait p.result? : BaseIO _)

inductive CheckStatus where
  | pass
  | fail
  deriving DecidableEq, Repr, Lean.ToJson, Lean.FromJson

structure CheckResult where
  name : String
  status : CheckStatus
  detail : String := ""
  /-- `IO.monoMsNow` when the check was recorded. The driver turns the stamps into each check's
  time (`MitosGateTest.Driver.timed`); a check built without `expect` keeps 0. -/
  stampMs : Nat := 0
  deriving Repr, Lean.ToJson, Lean.FromJson

/-- A suite's checks run here. Each records a result; none prints. -/
abbrev CheckM := StateRefT (Array CheckResult) IO

structure Suite where
  module : SuiteId
  run : Context → CheckM Unit

open Lean in
public initialize suiteTag : TagAttribute ←
  registerTagAttribute `mitos_suite "suite run by lake test"

def Suite.path (s : Suite) : String := s.module.path

/-- Record one check. A failed check keeps `detail`; a passed one drops it. -/
def expect (name : String) (ok : Bool) (detail : String := "") : CheckM Unit := do
  let stampMs ← IO.monoMsNow
  modify (·.push { name, status := if ok then .pass else .fail, detail := if ok then "" else detail, stampMs })

def expectEq [BEq α] [Repr α] (name : String) (got want : α) : CheckM Unit :=
  expect name (got == want) s!"got {repr got}, want {repr want}"

/-- `got` contains `part`. -/
def expectContains (name got part : String) : CheckM Unit :=
  expect name ((got.splitOn part).length > 1) s!"{repr part} is not in {repr got}"

def CheckResult.passed (r : CheckResult) : Bool := r.status == .pass

/-- The log line of one check, kept on one line by `MitosGate.ciLine`. -/
def CheckResult.render (r : CheckResult) : String :=
  MitosGate.ciLine <| match r.status with
    | .pass => s!"ok   {r.name}"
    | .fail => s!"FAIL {r.name}: {r.detail}"

end MitosGateTest
