import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Int
example : Int.negSucc 1 = -[1+1] := rfl
end Int

namespace Mitos.Refute
open Mitos Mitos.Rules Mitos.Rules.Examples Mitos.Impl.Rules

theorem edges_exact : ¬ EdgesExact Impl.Rules.resolve Impl.Rules.edges := by
  intro h
  have := h Go.table small Go.table_ok (by decide) edge
  revert this
  simp only [Impl.Rules.edges, edgesOf, Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

end Mitos.Refute
