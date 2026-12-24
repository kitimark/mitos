module

public import MitosGate.Lint
public import MitosGate.ImportsCli
public import MitosGate.VendorCli
public import MitosGate.Manifests
public import MitosGate.Accept
public import MitosGate.AcceptAll
public import MitosGate.AcceptanceCi
public import MitosGate.BuiltScan
public import MitosGate.CoreContract
public import MitosGate.Corpus
public import MitosGate.RunBoundary
public import MitosGate.ContentId
public import MitosGate.CheatsRun
public import MitosGate.SandboxCli
public import MitosGate.WorkflowCli
public import MitosGate.Workflow.UnitCache.Read
public import MitosGate.SuitesCli
public import MitosGate.Worker

/-!
The gate: what `mitos-gate` (`gate/Main.lean`) links. The `lake test` driver
(`gate-test/MitosGateTest/Main.lean`) imports it too, so it links the same compiled gate, and a
suite, which the driver loads at run time (`MitosGateTest.Discover`), calls that compiled code.
-/
