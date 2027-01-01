module

import Ir.Rows.Operations
meta import Ir.Rows.Operations

/-! # What is checked of all rows together -/

namespace Ir.Rows

-- Of two rows with one name the second would say nothing.
#guard twice all == []
-- The rows tell facts of a protocol only by the words of its rules, as `Promise.withRows` asks.
#guard fits grpcFacts all && fits httpFacts all

end Ir.Rows
