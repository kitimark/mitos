module

public import Mitos.Core.Respond.Obligation
public import Std.Data.TreeSet

@[expose] public section

/-! The lists of a result, in the one order that `Mitos.Query.Result.Ok` asks for. -/

namespace Mitos.Impl.Respond

open Mitos.Rules (Value Derivation)

/-- The members of `l` in increasing order. Of those that `o` holds equal, one stays. A `mergeSort`
would not do, since the kernel cannot unfold it, and a refutation of a mutant has to compute. -/
def sortBy {α : Type} (o : α → α → Ordering) (l : List α) : List α :=
  (l.foldl (·.insert ·) (∅ : Std.TreeSet α o)).toList

/-- The derivations of each value, the values in the order in which they first appear. -/
def group (ds : List Derivation) : List (Value × List Derivation) :=
  ds.foldr (fun d gs =>
    (d.value, d :: (gs.filter (·.1 == d.value)).flatMap (·.2)) :: gs.filter (·.1 != d.value)) []

end Mitos.Impl.Respond
