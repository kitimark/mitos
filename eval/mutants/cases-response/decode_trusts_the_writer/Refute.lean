import Mitos.Impl.Query
import Mitos.Core.Query.SchemaExamples

namespace Mitos.Refute
open Mitos Mitos.Query

theorem schema_exact : ¬ SchemaExact encode Impl.Query.decode := by
  intro h
  let r : Response := .result (Examples.twoGaps [1, 0])
  have hr : Impl.Query.decode (encode r) = some r := by decide +kernel
  exact absurd ((h _ _).1 hr).1 (by decide +kernel)

end Mitos.Refute
