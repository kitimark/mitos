module

public import Cli.Declared
meta import Cli.Declared

public section

/-!
# What `mitos show` prints of a declaration that has no room

It is a part without a hole, and the rest is said with the lines to ask for. So nothing is left out in silence (`window_all`).
-/

namespace Cli.Commands
open Decl

def placeOf (d : Decl) : String := s!"{d.file}:{d.first}" ++ if d.last == d.first then "" else s!"-{d.last}"

/-- A line with its end. -/
def sizeOf (l : String) : Nat := l.length + 1

/-- More signs of one line are not shown. A file that a program made small has 100,000 in one. -/
def widest : Nat := 1000

def narrow (l : String) : String := if l.length ≤ widest then l else s!"{l.take widest} … {l.length - widest} more signs in this line (--all)"

/-- So many lines are shown if a name has many meanings. -/
def many_ : Nat := 120

/-- The ones that have room, one after the other, and those that have none. -/
def fits (size : Decl → Nat) : (room : Nat) → List Decl → List Decl × List Decl
  | _, [] => ([], [])
  | room, d :: ds => if size d ≤ room then let (a, b) := fits size (room - size d) ds; (d :: a, b) else let (a, b) := fits size room ds; (a, d :: b)

/-- Numbers that follow each other, as the first and the last one. -/
def runs (ns : List Nat) : List (Nat × Nat) := (ns.foldl add []).reverse
where add : List (Nat × Nat) → Nat → List (Nat × Nat)
  | (a, b) :: out, n => if n == b + 1 then (a, n) :: out else (n, n) :: (a, b) :: out
  | [], n => [(n, n)]

#guard runs [1, 2, 3, 7, 9, 10] == [(1, 3), (7, 7), (9, 10)] && runs [] == []

structure Window where
  before : Nat
  lines : List (Nat × String)
  after : Nat

/-- The part of these lines that is shown, in `room` lines of 50 signs. It begins with the first line. If some lines were asked
for it is these, and if that is one line, also those around it. -/
def window (size : String → Nat) (room first : Nat) (asked : Option (Nat × Nat)) (ls : List (Nat × String)) : Window :=
  let start := match asked with
    | none => 0
    | some (a, b) => if a == b then a - first - room / 3 else a - first
  let most := match asked with
    | some (a, b) => if a < b then min room (b + 1 - a) else room
    | none => room
  let (shown, after) := cut (fun (_, l) => size (narrow l)) most (50 * room) (ls.drop start)
  { before := min start ls.length, lines := shown, after }

/-- **What is shown and what is said to be before and after it are all of the lines.** -/
theorem window_all (size : String → Nat) (room first : Nat) (asked : Option (Nat × Nat)) (ls : List (Nat × String)) :
    let w := window size room first asked ls
    w.before + w.lines.length + w.after = ls.length ∧ w.lines <+: ls.drop w.before := by
  intro w
  simp only [w, window]
  generalize (match asked with | some (a, b) => if a < b then min room (b + 1 - a) else room | none => room) = most
  generalize (match asked with | none => 0 | some (a, b) => if a == b then a - first - room / 3 else a - first) = start
  obtain ⟨h, n⟩ := cut_all (fun ((_, l) : Nat × String) => size (narrow l)) most (50 * room) (ls.drop start)
  constructor
  · simp only [List.length_drop] at n
    omega
  · by_cases hs : start ≤ ls.length
    · rw [Nat.min_eq_left hs]; exact h
    · rw [Nat.min_eq_right (by omega), List.drop_length]
      rw [List.drop_eq_nil_of_le (by omega : ls.length ≤ start)] at h ⊢
      exact h

private def ten := (List.range 10).map fun i => (i + 1, "x")
#guard ((window sizeOf 4 1 none ten).lines.map (·.1), (window sizeOf 4 1 none ten).after) == ([1, 2, 3, 4], 6)
#guard let w := window sizeOf 4 1 (some (5, 7)) ten; (w.before, w.lines.map (·.1), w.after) == (4, [5, 6, 7], 3)
#guard let w := window sizeOf 3 1 (some (5, 5)) ten; (w.before, w.lines.map (·.1), w.after) == (3, [4, 5, 6], 4)

end Cli.Commands
