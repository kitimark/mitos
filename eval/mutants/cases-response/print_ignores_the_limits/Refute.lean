import Mitos.Impl.Query
import Mitos.Core.Query.SchemaExamples

namespace Mitos.Refute
open Mitos Mitos.Query

theorem print_exact : ¬ PrintExact Impl.Query.print := by
  intro h
  let r : Response := .result { Examples.providers with coverage := ⟨2 ^ 53, 0, []⟩ }
  exact absurd ((h r _).1 rfl).1 (by decide +kernel)

end Mitos.Refute
