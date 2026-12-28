import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

namespace Mitos.Refute
open Mitos Mitos.Rules Mitos.Rules.Examples Mitos.Impl.Rules

/-- The case leaves the plain answer alone. -/
example : Impl.Rules.resolve Go.table small .dependency = [good] := by
  simp only [Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

def fs : Scan := { placed := [{ needDb with scope := .test }, bindDb 1 "deploy", orders] }

def boundEdge : Edge :=
  { requiringRepo := "web", providingRepo := "orders", ident := ⟨"env", "DB"⟩, scope := .runtime
    key := ⟨"chain.bound", [], [0, 1, 2]⟩, status := .confirmed, through := ["deploy"]
    assumes := [.extractor "env.need", .extractor "env.bind", .extractor "svc.have"] }

theorem edges_exact : ¬ EdgesExact Impl.Rules.resolve Impl.Rules.edges := by
  intro h
  have := h chainTable fs chainTable_ok (by decide) { boundEdge with scope := .test }
  revert this
  simp only [Impl.Rules.edges, edgesOf, Impl.Rules.resolve, known, index, held, lookup_eq]
  decide

end Mitos.Refute
