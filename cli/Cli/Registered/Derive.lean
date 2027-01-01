module

public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# All that some rules give

A rule fires when each thing that it needs is there. The reader for Lean in `readers/lean` is built with this file and `Needs.lean`, by
the Lean of the project. So they import only what comes with Lean, and the proofs are in files of their own.
-/

set_option autoImplicit false

@[expose] public section

namespace Registered

variable {α : Type} [BEq α] [Hashable α]

structure Derive.State (α : Type) [BEq α] [Hashable α] where
  known : Std.HashSet α
  todo : List α
  /-- Rules that wait, by the next thing that they need: what each gives, and what else it needs. -/
  later : Std.HashMap α (List (α × List α))

/-- Take a rule: it fires, or it waits for the first thing that is not there. -/
def Derive.State.take (s : State α) (r : α × List α) : State α :=
  match r.2.dropWhile s.known.contains with
  | [] => { s with todo := r.1 :: s.todo }
  | y :: ys => { s with later := s.later.insert y ((r.1, ys) :: s.later.getD y []) }

/-- `rules x` are the rules whose first need is `x`: what each gives, and what else it needs. -/
def Derive.run (rules : α → List (α × List α)) : Nat → State α → State α
  | 0, s => s
  | fuel + 1, s =>
    match s.todo.dropWhile s.known.contains with
    | [] => { s with todo := [] }
    | x :: rest => run rules fuel ((s.later.getD x [] ++ rules x).foldl .take { s with known := s.known.insert x, todo := rest })

/-- What `start` gives, so that more can be added to it. -/
def Derive.begin (rules : α → List (α × List α)) (fuel : Nat) (start : List α) : State α := run rules fuel ⟨∅, start, ∅⟩

/-- What the rules give if `more` is there too. Only what is new costs time. -/
def Derive.State.add (s : State α) (rules : α → List (α × List α)) (fuel : Nat) (more : List α) : Std.HashSet α :=
  (run rules fuel { s with todo := more }).known

def derive (rules : α → List (α × List α)) (fuel : Nat) (start : List α) : Std.HashSet α := (Derive.begin rules fuel start).known

/-- What the rules give if `more` is there too, without what is known already. Nobody copies that, so many can ask the same state. -/
def Derive.State.also (s : State α) (rules : α → List (α × List α)) (fuel : Nat) (more : List α) : Std.HashSet α :=
  let new (x : α) : Bool := !s.known.contains x
  let rest (rs : List (α × List α)) := (rs.filter (new ·.1)).map fun r => (r.1, r.2.filter new)
  derive (fun x => rest (s.later.getD x [] ++ rules x)) fuel (more.filter new)

end Registered
