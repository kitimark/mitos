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
def Derive.run (rules : α → List (α × List α)) : Nat → State α → Std.HashSet α
  | 0, s => s.known
  | fuel + 1, s =>
    match s.todo.dropWhile s.known.contains with
    | [] => s.known
    | x :: rest => run rules fuel ((s.later.getD x [] ++ rules x).foldl .take { s with known := s.known.insert x, todo := rest })

def derive (rules : α → List (α × List α)) (fuel : Nat) (start : List α) : Std.HashSet α :=
  Derive.run rules fuel ⟨∅, start, ∅⟩

end Registered
