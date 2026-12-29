module

public import Cli.Names
public import Mitos.Find
public import Mitos.Verdict
public import Mitos.Ways

public section

/-!
# One walk, as people see it
-/

namespace Cli
open Mitos

/-- One step of a walk. -/
structure Hop where
  before : State
  link : Link
  after : State

/-- What people see of an answer: `code at the start` is `code`. -/
structure Seen where
  marks : Marks
  /-- Nearest first. -/
  nearest : List (State × Nat)
  way : State → List (State × Link)
  holes : List Hole
  complete : Bool
  never : (State → Bool) → Verdict
  must : (State → Bool) → Verdict

private def _root_.Mitos.Answer.seen {G : Graph} {q : Query} {starts : List State} (a : Answer G q starts) (holes : List Hole) : Seen :=
  -- If a walk came to both points, only the plain one leads on.
  let shown (s : State) := s == shownState s || !a.marks.contains (shownState s)
  let marks := a.marks.fold (init := (∅ : Marks)) fun m s k =>
    if shown s then m.insert (shownState s) { k with parent := k.parent.map fun (p, l) => (shownState p, l) } else m
  { marks, holes, complete := holes.isEmpty
    nearest := a.nearest.filterMap fun (s, d) => if shown s then some (shownState s, d) else none
    way := fun s => (a.way (if a.marks.contains s then s else { s with point := s.point ++ mark })).map fun (t, l) => (shownState t, l)
    never := fun p => a.never (p ∘ shownState), must := fun p => a.must (p ∘ shownState) }

structure Walked where
  start : State
  back : Bool
  answer : Seen
  hops : List Hop
  doubts : List String
  given : List String
  /-- Points that had to lead on and do not. -/
  stuck : List State
  /-- What a reader says of the start, if the answer is complete. -/
  note : Option String := none
  /-- See `Apart`. -/
  why : State → Option String := fun _ => none
  main : List String := []
  /-- An answer can show only what is in one folder. It is complete only if all of the walk is, because a way can leave the
  folder and come back. -/
  folder : String := ""
  within : String → Bool := fun _ => true

/-- Who an answer trusts. -/
def givenOf {G : Graph} {q : Query} {starts : List State} (a : Answer G q starts) : List String :=
  unique (a.given.flatMap (·.who))

/-- The end of the first line of an answer. An answer that needs no source names none. -/
def givenText (who : List String) : String := if who.isEmpty then "." else s!", given {", ".intercalate who}."

/-- What a reader says of a name, for a complete answer about who uses it. -/
def Wired.note (w : Wired) (s : State) (back complete : Bool) : Option String :=
  if back && complete then w.read.findSome? (·.notes[s.name]?) else none

def Wired.why (w : Wired) (s : State) : Option String := w.read.findSome? (·.apart[s.name]?)

def Wired.walk (w : Wired) (start : State) (back : Bool) : IO Walked := do
  let some a := ask w.graph (w.query back) (w.config.begin [start]) | throw (.userError "the search did not pass its check")
  let must := (w.config.points.filter (·.mustLead)).map (·.name)
  -- A project can have half a million holes, so they are looked through once.
  let holes := a.holes
  return { start, back, answer := a.seen holes, hops := a.hops.map fun (s, l, t) => ⟨shownState s, l, shownState t⟩, doubts := unique (holes.map (·.why)), given := givenOf a
           stuck := a.stuck fun s => must.contains s.point, note := w.note start back holes.isEmpty
           why := w.why, main := (w.config.points.filter (·.main)).map (·.name) }

end Cli
