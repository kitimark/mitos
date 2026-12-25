module

public import MitosGateTest.Suite.Extract
meta import MitosGateTest.Suite

public section

namespace MitosGateTest.Suite.ExtractTypesEven

@[expose, mitos_suite] def suite : Suite where
  module := this_module%
  run := Extract.onHost (Extract.declaring 0)

end MitosGateTest.Suite.ExtractTypesEven
