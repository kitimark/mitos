import Mitos.Impl.Query
import Mitos.Core.Query.SchemaExamples

namespace Mitos.Refute
open Mitos Mitos.Query

theorem schema_exact : ¬ SchemaExact encode Impl.Query.decode := by
  intro h
  let r : Response := .error ⟨.invalidRequest, ""⟩
  have hr : Impl.Query.decode (.obj [("version", .num 2),
      ("error", .obj [("code", .str "invalid_request"), ("message", .str "")])]) = some r := by
    decide +kernel
  have := ((h _ _).1 hr).2
  simp [r, encode, version] at this

end Mitos.Refute
