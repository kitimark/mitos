module

public import Mitos.Core.Spec.Run
public import Std.Data.HashMap

@[expose] public section

/-! Observations by a key. This is all that the resolver knows of hash maps, and `lookup_eq` says what
they give, so a proof or a refutation about the resolver rewrites with it once and computes. -/

namespace Mitos.Impl.Rules

open Mitos.Run (Placed)

structure Lookup (κ : Type) where
  all : List Placed
  get : κ → List Placed

variable {κ : Type} [BEq κ] [Hashable κ]

def buckets (key : Placed → Option κ) (ps : List Placed) : Std.HashMap κ (List Placed) :=
  ps.foldr (fun p m =>
    match key p with
    | some k => m.insert k (p :: m.getD k [])
    | none => m) {}

/-- The map is built once, when the lookup is. -/
def lookup (key : Placed → Option κ) (ps : List Placed) : Lookup κ :=
  let m := buckets key ps
  { all := ps, get := fun k => m.getD k [] }

/-- The observations of a key are in their order, and those without a key are under none. -/
theorem lookup_eq [LawfulBEq κ] [LawfulHashable κ] (key : Placed → Option κ) (ps : List Placed) :
    lookup key ps = { all := ps, get := fun k => ps.filter fun p => key p == some k } := by
  simp only [lookup, Lookup.mk.injEq, true_and]
  funext k
  induction ps with
  | nil => simp [buckets]
  | cons p ps ih =>
    simp only [buckets, List.foldr_cons] at ih ⊢
    cases h : key p with
    | none => simpa [h] using ih
    | some k' =>
      by_cases hk : k' = k
      · subst hk; simp [h, ih]
      · simp [h, hk, ih, Std.HashMap.getD_insert]

end Mitos.Impl.Rules
