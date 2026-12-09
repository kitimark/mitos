module

public import Lean.Elab.Term
public import Lean.Util.Path
public import MitosGate.Util
meta import Lean.Elab.Term

@[expose] public section

/-!
The shape of a `lake test` suite. A suite is one module under `gate-test/MitosGateTest/Suite/`. Its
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
  (Lean.modToFilePath "gate-test" id "lean").toString

/-- What the driver gives every suite. -/
structure Context where
  /-- The repository root. `lake test` runs the driver there. -/
  root : System.FilePath
  /-- The modules of `MitosGateTest.Registry.all`, for `Suite.Reachability`, which the registry
  imports and so cannot import. -/
  registered : List SuiteId

inductive CheckStatus where
  | pass
  | fail
  deriving DecidableEq, Repr

structure CheckResult where
  name : String
  status : CheckStatus
  detail : String := ""
  deriving Repr

/-- A suite's checks run here. Each records a result; none prints. -/
abbrev CheckM := StateRefT (Array CheckResult) IO

structure Suite where
  module : SuiteId
  run : Context → CheckM Unit

def Suite.path (s : Suite) : String := s.module.path

/-- Record one check. A failed check keeps `detail`; a passed one drops it. -/
def expect (name : String) (ok : Bool) (detail : String := "") : CheckM Unit :=
  modify (·.push { name, status := if ok then .pass else .fail, detail := if ok then "" else detail })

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
