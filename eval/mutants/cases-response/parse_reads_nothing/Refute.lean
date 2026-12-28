import Mitos.Impl.Query
import Mitos.Core.Query.SchemaExamples

namespace Mitos.Refute
open Mitos Mitos.Query

theorem bytes_round_trip :
    ¬ BytesRoundTrip Response.Fits Impl.Query.print (·.bind Impl.Query.parse) := by
  intro h
  have := h (.error ⟨.invalidRequest, ""⟩) trivial (by decide +kernel)
  obtain ⟨_, -, hp⟩ := Option.bind_eq_some_iff.1 this
  exact nomatch hp

end Mitos.Refute
