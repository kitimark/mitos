import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Mitos.Refute
open Mitos Mitos.Rules Mitos.Rules.Examples Mitos.Impl.Rules

def fs : Scan := { placed := [{ need with scope := .dev }, sdk] }

theorem edges_exact : ¬ EdgesExact Impl.Rules.resolve Impl.Rules.edges := by
  intro h
  have := h Go.table fs Go.table_ok (by decide) { edge with scope := .dev }
  revert this
  simp only [Impl.Rules.edges, edgesOf, Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

end Mitos.Refute
