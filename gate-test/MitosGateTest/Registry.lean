module

public import MitosGateTest.Suite.AcceptAll
public import MitosGateTest.Suite.AcceptRecord
public import MitosGateTest.Suite.Audits
public import MitosGateTest.Suite.BuiltCheck
public import MitosGateTest.Suite.CheatsRunner
public import MitosGateTest.Suite.CheatsShard
public import MitosGateTest.Suite.ChildTimeout
public import MitosGateTest.Suite.CiLogSanitize
public import MitosGateTest.Suite.CiSelect
public import MitosGateTest.Suite.ContentId
public import MitosGateTest.Suite.Corpus
public import MitosGateTest.Suite.Driver
public import MitosGateTest.Suite.Extract
public import MitosGateTest.Suite.Imports
public import MitosGateTest.Suite.Judgment
public import MitosGateTest.Suite.LandCloses
public import MitosGateTest.Suite.LintAllowlist
public import MitosGateTest.Suite.LintRatchet
public import MitosGateTest.Suite.LockCases
public import MitosGateTest.Suite.LockHeader
public import MitosGateTest.Suite.LockMeaning
public import MitosGateTest.Suite.LockReach
public import MitosGateTest.Suite.ModelFiles
public import MitosGateTest.Suite.OutcomeKernels
public import MitosGateTest.Suite.Parallel
public import MitosGateTest.Suite.Reachability
public import MitosGateTest.Suite.RunBoundary
public import MitosGateTest.Suite.RunLog
public import MitosGateTest.Suite.SandboxArgv
public import MitosGateTest.Suite.SandboxAuthor
public import MitosGateTest.Suite.SuitesVerify
public import MitosGateTest.Suite.SandboxProbes
public import MitosGateTest.Suite.SuitesVerifyGateTests
public import MitosGateTest.Suite.WatchAudit
public import MitosGateTest.Suite.WatchCli
public import MitosGateTest.Suite.WorkflowCacheKey
public import MitosGateTest.Suite.WorkflowCiShape
public import MitosGateTest.Suite.WorkflowCli
public import MitosGateTest.Suite.WorkflowNoCache
public import MitosGateTest.Suite.WorkflowPins
public import MitosGateTest.Suite.WorkflowSelect
public import MitosGateTest.Suite.YamlViewProperty
import all Init.Prelude

@[expose] public section

/-!
Every suite that `lake test` runs. `Suite.Reachability` fails when a file under
`gate-test/MitosGateTest/Suite/` is missing here, and `mitos-gate suites verify --prefix lean-tests`
refuses a record that lacks one of those files.
-/

namespace MitosGateTest.Registry

def all : List Suite :=
  [ Suite.AcceptAll.suite,
    Suite.AcceptRecord.suite,
    Suite.Audits.suite,
    Suite.BuiltCheck.suite,
    Suite.CheatsRunner.suite,
    Suite.CheatsShard.suite,
    Suite.ChildTimeout.suite,
    Suite.CiLogSanitize.suite,
    Suite.CiSelect.suite,
    Suite.ContentId.suite,
    Suite.Corpus.suite,
    Suite.Driver.suite,
    Suite.Extract.suite,
    Suite.Imports.suite,
    Suite.Judgment.suite,
    Suite.LandCloses.suite,
    Suite.LintAllowlist.suite,
    Suite.LintRatchet.suite,
    Suite.LockCases.suite,
    Suite.LockHeader.suite,
    Suite.LockMeaning.suite,
    Suite.LockReach.suite,
    Suite.ModelFiles.suite,
    Suite.OutcomeKernels.suite,
    Suite.Parallel.suite,
    Suite.Reachability.suite,
    Suite.RunBoundary.suite,
    Suite.RunLog.suite,
    Suite.SandboxArgv.suite,
    Suite.SandboxAuthor.suite,
    Suite.SuitesVerify.suite,
    Suite.SandboxProbes.suite,
    Suite.SuitesVerifyGateTests.suite,
    Suite.WatchAudit.suite,
    Suite.WatchCli.suite,
    Suite.WorkflowCacheKey.suite,
    Suite.WorkflowCiShape.suite,
    Suite.WorkflowCli.suite,
    Suite.WorkflowNoCache.suite,
    Suite.WorkflowPins.suite,
    Suite.WorkflowSelect.suite,
    Suite.YamlViewProperty.suite ]

/-- No module is listed twice, so each suite file gets one row of `record.tsv`. -/
theorem all_modules_nodup : (all.map (·.module)).Nodup := by
  decide

end MitosGateTest.Registry
