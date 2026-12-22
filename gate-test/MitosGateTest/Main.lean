module

public import Bench.Compare
public import Bench.Usage
public import MitosGate
public import MitosGate.AcceptanceEvidence
public import MitosGate.Parallel
public import MitosGate.Upgrade
public import MitosGateTest.Cases
public import MitosGateTest.Entry
public import MitosGateTest.Native
public import MitosGateTest.Fixtures
public import TestSupport.Offline
public import PR.Client

/-!
The `lake test` driver (`testDriver = "«mitos-test»"` in `lakefile.toml`): `MitosGateTest.Entry` on
the layout `Discover.gate`, from the directory `lake test` runs it in, the repository root. It imports the gate (`MitosGate`), so the suites call the gate's compiled code,
and `MitosGateTest.Fixtures`, so `lake test` compiles every fixture module of the gate. It imports
`MitosGate.Parallel` for the mutant runner and `MitosGate.AcceptanceEvidence` for the timing
trial so their suites also call compiled code. Neither module needs to enter `mitos-gate`.
-/

public def main (args : List String) : IO UInt32 := do
  if let "--native" :: rest := args then
    return ← MitosGateTest.Native.run (← IO.currentDir) rest
  MitosGateTest.Entry.run MitosGateTest.Discover.gate args
