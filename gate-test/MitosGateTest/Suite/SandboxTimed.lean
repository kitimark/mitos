module

public import MitosGateTest.Suite.SandboxProbes
meta import MitosGateTest.Suite

public section

namespace MitosGateTest.Suite.SandboxTimed

@[expose, mitos_suite] def suite : Suite where
  module := this_module%
  run := SandboxProbes.withFixture SandboxProbes.timedProbes

end MitosGateTest.Suite.SandboxTimed
