module

public import Mitos.Impl.Modules.Reach

@[expose] public section

/-!
# The routes between two nodes

There can be more routes than anyone can list, so the search takes a step only when a route within the
bound goes on from there. Then each step that it takes is on a route that it lists, and it stops at the
first route past the limit.
-/

namespace Mitos.Impl.Modules

open Mitos.Modules (Step Listed Routes cut)

def reversed {α : Type} (s : Step α) : Step α := { s with user := s.file, file := s.user }

/-- The steps from `a` or after it to `b` or before it. -/
def between {α : Type} [DecidableEq α] [Hashable α] (ss : List (Step α)) (a b : α) : List (Step α) :=
  let after := setOf ((reach (ss.map reversed) a).map (·.1))
  let before := setOf ((reach ss b).map (·.1))
  ss.filter fun s => (s.user == a || after.get s.user) && (s.file == b || before.get s.file)

/-- Takes away the steps to a file that imports nothing, until none is left. On a cycle it comes to a
round that takes nothing away. -/
def acyclic {α : Type} [DecidableEq α] [Hashable α] : Nat → List (Step α) → Bool
  | 0, ss => ss.isEmpty
  | n + 1, ss =>
    let users := setOf (ss.map (·.user))
    let rest := ss.filter fun s => users.get s.file
    rest.isEmpty || (rest.length < ss.length && acyclic n rest)

/-- `acyclic` without its sets, so a refutation can compute it. -/
def acyclicIn {α : Type} [DecidableEq α] : Nat → List (Step α) → Bool
  | 0, ss => ss.isEmpty
  | n + 1, ss =>
    let rest := ss.filter fun s => (ss.map (·.user)).contains s.file
    rest.isEmpty || (rest.length < ss.length && acyclicIn n rest)

theorem acyclic_eq {α : Type} [DecidableEq α] [Hashable α] (n : Nat) (ss : List (Step α)) :
    acyclic n ss = acyclicIn n ss := by
  induction n generalizing ss with
  | zero => rfl
  | succ n ih => simp only [acyclic, acyclicIn, setOf_eq, ih]

/-- The length of the shortest route from a node to `b` that goes through no node of a list. Without a
cycle no route comes back to where it was, so one search from `b` answers for every list. -/
def left {α : Type} [DecidableEq α] [Hashable α] (ss : List (Step α)) (b : α) :
    Ask (List α) (Ask α (Option Nat)) :=
  if acyclic ss.length ss then
    let d := dict (reach ss b)
    { get := fun _ => d }
  else { get := fun seen => dict (reach (ss.filter (·.user ∉ seen)) b) }

/-- Goes on from `u` with at most the given number of steps. `pre` is the way to `u`, the last step first,
and `seen` the files on it. -/
def search {α : Type} [DecidableEq α] (own : α → List (Step α)) (b : α)
    (left : List α → Ask α (Option Nat)) (limit : Nat) :
    Nat → (pre : List (Step α)) → (seen : List α) → (u : α) → Found α → Found α
  | 0, _, _, _, f => f
  | n + 1, pre, seen, u, f =>
    let near := left (u :: seen)
    (own u).foldl (fun f s =>
      if limit < f.count then f
      else if s.file = b then { f with routes := (s :: pre).reverse :: f.routes, count := f.count + 1 }
      else if s.file ∈ u :: seen then f
      else match near.get s.file with
        | none => f
        | some d =>
          if d ≤ n then search own b left limit n (s :: pre) (u :: seen) s.file f
          else { f with longer := true }) f

def listed {α : Type} [DecidableEq α] [Hashable α] (ss : List (Step α)) (a b : α)
    (n limit : Nat) : Option (Listed α) :=
  let left := left ss b
  match (left.get []).get a with
  | none => some ⟨[], false⟩
  | some d =>
    if n < d then some ⟨[], true⟩
    else
      let own := group (·.user) ss
      let f := search own.get b left.get limit n [] [] a {}
      if limit < f.count then none else some ⟨f.routes.reverse, f.longer⟩

/-- One route, by going nearer to `b` at each step. -/
def walk {α : Type} [DecidableEq α] (own : α → List (Step α)) (b : α)
    (dist : α → Option Nat) : Nat → α → Option (List (Step α))
  | 0, _ => none
  | n + 1, u =>
    match (own u).find? (·.file = b) with
    | some s => some [s]
    | none =>
      match (own u).find? fun s => (dist s.file).any fun k => (dist u).any (k < ·) with
      | some s => (walk own b dist n s.file).map (s :: ·)
      | none => none

/-- Those of the imports without which no way from `a` to `b` is left. -/
def needed {α : Type} [DecidableEq α] [Hashable α] (ss : List (Step α)) (a b : α)
    (is : List Nat) : List Nat :=
  (distinct is).filter fun i => ((reach (cut [i] ss) b).lookup a).isNone

/-- An import that every route needs is on any one of them, so only the imports of one route are tried. -/
def sole {α : Type} [DecidableEq α] [Hashable α] (ss : List (Step α)) (a b : α) : List Nat :=
  let near := reach ss b
  let dist := dict near
  if (dist.get a).isNone then []
  else
    let own := group (·.user) ss
    needed ss a b (((walk own.get b dist.get near.length a).getD ss).map (·.imp))

def routes : Mitos.Modules.Router := fun _ _ _ ss a b n limit =>
  let ss := between ss a b
  { listed := listed ss a b n limit, between := ss, sole := sole ss a b }

end Mitos.Impl.Modules
