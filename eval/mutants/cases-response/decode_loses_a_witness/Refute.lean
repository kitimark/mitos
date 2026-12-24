import Mitos.Impl.Query
import Mitos.Core.Query.SchemaExamples

namespace Mitos.Refute
open Mitos Mitos.Query

theorem schema_exact : ¬ SchemaExact encode Impl.Query.decode := by
  intro h
  let r : Response := .result Examples.trace
  have hr : Impl.Query.decode (encode r) = none := by decide +kernel
  have hs := (h (encode r) r).2 ⟨by decide +kernel, rfl⟩
  exact nomatch hr.symm.trans hs

end Mitos.Refute
