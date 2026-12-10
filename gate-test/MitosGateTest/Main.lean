module

public import MitosGateTest.Driver
public import MitosGateTest.Fixtures
public import MitosGateTest.Registry

/-!
The `lake test` driver (`testDriver = "«mitos-test»"` in `lakefile.toml`): `MitosGateTest.Driver`
on the suites of `MitosGateTest.Registry.all`, from the directory `lake test` runs it in, the
repository root. It also imports `MitosGateTest.Fixtures`, so `lake test` compiles every fixture
module of the gate.
-/

public def main (args : List String) : IO UInt32 := do
  MitosGateTest.Driver.run
    { root := ← IO.currentDir, registry := MitosGateTest.Registry.all,
      runId := ← IO.getEnv "GITHUB_RUN_ID" } args
