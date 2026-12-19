module

public import Bench.Compare
public import Bench.Usage
public import MitosGate
public import MitosGate.AcceptanceEvidence
public import MitosGate.Parallel
public import MitosGate.Upgrade
public import MitosGateTest.Cases
public import MitosGateTest.Discover
public import MitosGateTest.Driver
public import MitosGateTest.Native
public import MitosGateTest.Fixtures
public import TestSupport.Offline
public import PR.Client

/-!
The `lake test` driver (`testDriver = "«mitos-test»"` in `lakefile.toml`): `MitosGateTest.Driver`
on the suites that `MitosGateTest.Discover.find` loads, after `Discover.buildSuites` builds them,
from the directory `lake test` runs it in, the repository root. It imports the gate (`MitosGate`), so the suites call the gate's compiled code,
and `MitosGateTest.Fixtures`, so `lake test` compiles every fixture module of the gate. It imports
`MitosGate.Parallel` for the mutant runner and `MitosGate.AcceptanceEvidence` for the timing
trial so their suites also call compiled code. Neither module needs to enter `mitos-gate`.
-/

public def main (args : List String) : IO UInt32 := do
  let root ← IO.currentDir
  if let "--native" :: rest := args then return ← MitosGateTest.Native.run root rest
  let found ← try
      match ← MitosGateTest.Discover.buildSuites root with
      | some e => pure (.error [e])
      | none => MitosGateTest.Discover.find root
    catch e => pure (.error [s!"the suites do not load: {e}"])
  match found with
  | .error ps =>
    for p in ps do IO.eprintln (MitosGate.ciLine s!"mitos-test: {p}")
    IO.eprintln "mitos-test: no suite ran"
    return 1
  | .ok l =>
    MitosGateTest.Driver.run
      { root, suites := l.suites, program := some l.env, runId := ← IO.getEnv "GITHUB_RUN_ID" } args
