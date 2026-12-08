import MitosGateTest.Suite.AcceptRecord
import MitosGateTest.Suite.CheatsRunner
import MitosGateTest.Suite.CiLogSanitize
import MitosGateTest.Suite.Driver
import MitosGateTest.Suite.LintAllowlist
import MitosGateTest.Suite.LintRatchet
import MitosGateTest.Suite.Reachability
import MitosGateTest.Suite.SuitesVerify

/-!
Every suite that `lake test` runs. `Suite.Reachability` fails when a file under
`gate-test/MitosGateTest/Suite/` is missing here, and `mitos-gate suites verify --prefix lean-tests`
refuses a record that lacks one of those files.
-/

namespace MitosGateTest.Registry

def all : List Suite :=
  [ Suite.AcceptRecord.suite,
    Suite.CheatsRunner.suite,
    Suite.CiLogSanitize.suite,
    Suite.Driver.suite,
    Suite.LintAllowlist.suite,
    Suite.LintRatchet.suite,
    Suite.Reachability.suite,
    Suite.SuitesVerify.suite ]

/-- No module is listed twice, so each suite file gets one row of `record.tsv`. -/
theorem all_modules_nodup : (all.map (·.module)).Nodup := by
  decide

end MitosGateTest.Registry
