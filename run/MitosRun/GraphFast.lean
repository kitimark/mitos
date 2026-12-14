module

public import Mitos.Core.Spec.Run
public import Std.Data.HashMap

@[expose] public section

/-!
`run/MitosRun/GraphFast.lean`: `Run.graph` with its facts looked up by id. The spec's `chainOf`
finds each fact of an edge with `fs.find?`, so `Run.graph` costs the number of edges times the
number of facts. `graphFast` looks them up in a hash map built once (`factIndex`), and
`graphFast_eq` proves it is `Run.graph`, for any facts.
-/

namespace MitosRun

open Mitos

/-- The facts by id; of two facts with one id, the first in the list, as `List.find?` gives it. -/
def factIndex (fs : List Located) : Std.HashMap Nat Located :=
  fs.foldr (fun l m => m.insert l.id l) {}

theorem factIndex_getElem? (fs : List Located) (i : Nat) :
    (factIndex fs)[i]? = fs.find? (·.id == i) := by
  induction fs with
  | nil => simp [factIndex]
  | cons l fs ih =>
    simp only [factIndex, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getElem?_insert, ih, List.find?_cons]
    by_cases h : l.id = i
    · simp [h]
    · have : (l.id == i) = false := by simpa using h
      rw [this]; simp

/-- `Run.chainOf`, by lookup. -/
def chainOfIdx (idx : Std.HashMap Nat Located) : Derivation → Option Chain
  | .direct r p => do
    let fr ← idx[r]?
    let fp ← idx[p]?
    pure (Chain.direct fr fp)
  | .bound r b p => do
    let fr ← idx[r]?
    let fb ← idx[b]?
    let fp ← idx[p]?
    pure (Chain.bound fr fb fp)

theorem chainOfIdx_factIndex (fs : List Located) :
    chainOfIdx (factIndex fs) = Run.chainOf fs := by
  funext d
  cases d <;> simp [chainOfIdx, Run.chainOf, factIndex_getElem?]

/-- `Run.graph`, with the facts of each edge looked up in `factIndex`. -/
def graphFast (R : Resolver) (fs : List Located) : List Run.Evidence :=
  let idx := factIndex fs
  (R fs).edges.filterMap fun e => (chainOfIdx idx e.key).map fun c => { edge := e, chain := c }

theorem graphFast_eq (R : Resolver) (fs : List Located) : graphFast R fs = Run.graph R fs := by
  simp only [graphFast, Run.graph, chainOfIdx_factIndex]

end MitosRun
