import MitosGateTest.Suite.AcceptRecord
import MitosGateTest.Suite.BuiltCheck
import MitosGateTest.Suite.CheatsRunner
import MitosGateTest.Suite.CheatsShard
import MitosGateTest.Suite.ChildTimeout
import MitosGateTest.Suite.CiLogSanitize
import MitosGateTest.Suite.CiSelect
import MitosGateTest.Suite.Driver
import MitosGateTest.Suite.Imports
import MitosGateTest.Suite.Judgment
import MitosGateTest.Suite.LandCloses
import MitosGateTest.Suite.LintAllowlist
import MitosGateTest.Suite.LintRatchet
import MitosGateTest.Suite.LockHeader
import MitosGateTest.Suite.LockMeaning
import MitosGateTest.Suite.ModelFiles
import MitosGateTest.Suite.OutcomeKernels
import MitosGateTest.Suite.Reachability
import MitosGateTest.Suite.SandboxArgv
import MitosGateTest.Suite.SuitesVerify
import MitosGateTest.Suite.SandboxProbes
import MitosGateTest.Suite.SuitesVerifyGateTests
import MitosGateTest.Suite.WatchAudit
import MitosGateTest.Suite.WatchCli
import MitosGateTest.Suite.WorkflowCacheKey
import MitosGateTest.Suite.WorkflowCli
import MitosGateTest.Suite.WorkflowNoCache
import MitosGateTest.Suite.WorkflowPins
import MitosGateTest.Suite.WorkflowSelect
import MitosGateTest.Suite.YamlViewProperty

/-!
Every suite that `lake test` runs. `Suite.Reachability` fails when a file under
`gate-test/MitosGateTest/Suite/` is missing here, and `mitos-gate suites verify --prefix lean-tests`
refuses a record that lacks one of those files.
-/

namespace MitosGateTest.Registry

def all : List Suite :=
  [ Suite.AcceptRecord.suite,
    Suite.BuiltCheck.suite,
    Suite.CheatsRunner.suite,
    Suite.CheatsShard.suite,
    Suite.ChildTimeout.suite,
    Suite.CiLogSanitize.suite,
    Suite.CiSelect.suite,
    Suite.Driver.suite,
    Suite.Imports.suite,
    Suite.Judgment.suite,
    Suite.LandCloses.suite,
    Suite.LintAllowlist.suite,
    Suite.LintRatchet.suite,
    Suite.LockHeader.suite,
    Suite.LockMeaning.suite,
    Suite.ModelFiles.suite,
    Suite.OutcomeKernels.suite,
    Suite.Reachability.suite,
    Suite.SandboxArgv.suite,
    Suite.SuitesVerify.suite,
    Suite.SandboxProbes.suite,
    Suite.SuitesVerifyGateTests.suite,
    Suite.WatchAudit.suite,
    Suite.WatchCli.suite,
    Suite.WorkflowCacheKey.suite,
    Suite.WorkflowCli.suite,
    Suite.WorkflowNoCache.suite,
    Suite.WorkflowPins.suite,
    Suite.WorkflowSelect.suite,
    Suite.YamlViewProperty.suite ]

/-- No module is listed twice, so each suite file gets one row of `record.tsv`. -/
theorem all_modules_nodup : (all.map (·.module)).Nodup := by
  decide

end MitosGateTest.Registry
