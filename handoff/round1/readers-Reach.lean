module

public import Std.Data.HashSet.Basic

@[expose] public section

/-!
# What a file can reach

Only definitions, because the reader for Lean compiles this file with the Lean of the project.
The theorems are in `ReachProofs`, which only the Lean of Mitos compiles.
-/

namespace Mitos.Reader
open Std

variable {α : Type} [BEq α] [Hashable α]

/-- Mark `b`, and keep it to be left later. -/
def mark (s : List α × HashSet α) (b : α) : List α × HashSet α :=
  if s.2.contains b then s else (b :: s.1, s.2.insert b)

/-- Leave each of `todo`. Each step leaves one, so `fuel` is the number of things that there are. -/
def leave (next : α → List α) : (fuel : Nat) → List α × HashSet α → HashSet α
  | 0, s => s.2
  | _, ([], seen) => seen
  | n + 1, (a :: todo, seen) => leave next n ((next a).foldl mark (todo, seen))

/-- All that `next` leads to from `start`, itself included. -/
def reach (next : α → List α) (count : Nat) (start : α) : HashSet α :=
  leave next count ([start], (∅ : HashSet α).insert start)

end Mitos.Reader
