module

public import MitosGateTest.Suite.Extract
meta import MitosGateTest.Suite

public section

namespace MitosGateTest.Suite.ExtractCache

@[expose, mitos_suite] def suite : Suite where
  module := this_module%
  run := Extract.onHost Extract.caching

end MitosGateTest.Suite.ExtractCache
