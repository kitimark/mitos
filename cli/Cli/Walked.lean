module

public import Cli.Graded
public import Cli.Programs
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

/-- What people see of an answer: `code at the start` and `code in its program` are `code`. -/
structure Seen where
  marks : Marks
  /-- Nearest first. -/
  nearest : List (State × Nat)
  way : State → List (State × Link)
  holes : List Hole
  complete : Bool
  never : (State → Bool) → Verdict
  must : (State → Bool) → Verdict

/-- The points that people see as this one. -/
def pointsOf (s : State) : List State := let p := shownState s; ["", mark, own, mark ++ own].map fun x => { p with point := p.point ++ x }

/-- A walk can come to one thing at more than one point. The nearest one is shown, and of two that are as near the plain one. -/
def _root_.Mitos.Mark.before (a : Mark) (s : State) (b : Mark) (t : State) : Bool :=
  a.depth < b.depth || a.depth == b.depth && s.point.length < t.point.length

def isShown (m : Marks) (s : State) : Bool :=
  (pointsOf s).all fun t => match m[t]?, m[s]? with | some b, some a => !b.before t a s | _, _ => true

def _root_.Mitos.Answer.seen {G : Graph} {q : Query} {starts : List State} (a : Answer G q starts) (holes : List Hole) : Seen :=
  let shown := isShown a.marks
  let marks := a.marks.fold (init := (∅ : Marks)) fun m s k =>
    if shown s then m.insert (shownState s) { k with parent := k.parent.map fun (p, l) => (shownState p, l) } else m
  { marks, holes, complete := holes.isEmpty
    nearest := a.nearest.filterMap fun (s, d) => if shown s then some (shownState s, d) else none
    way := fun s => (a.way (((pointsOf s).find? fun t => a.marks.contains t && shown t).getD s)).map fun (t, l) => (shownState t, l)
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
  /-- The same walk over some of its links. `Mitos.Answer.strong_iff` says what it has. -/
  only : (Link → Bool) → Option Seen := fun _ => none
  /-- How sure each link is (`Walked.judged`). -/
  grade : Link → Book.Grade := fun _ => .written
  /-- The rule for each reason. -/
  ruleOf : String → Book.Rule := Book.ofReason
  /-- See `Wired.unresolved` and `Wired.resolvers`. -/
  aside : String → Bool := fun _ => false
  resolves : List String := []
  /-- The walk over the links that the code writes, and over these and what fits. -/
  written : Option Seen := none
  fits : Option Seen := none
  /-- The walk without a step that only a library can take, with the holes that it meets, and who resolves a name on it. -/
  itself : Option Seen := none
  itselfResolves : List String := []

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
  let asked := w.asks (w.from_ back [start]) [] back
  let some a := ask w.graph asked.query asked.starts | throw (.userError "the search did not pass its check")
  -- Most servers of HTTP have clients elsewhere, so a route that nobody here calls is no finding.
  let must := (w.config.points.filter (·.mustLead)).map (·.name)
  -- A project can have half a million holes, so they are looked through once.
  let holes := a.holes
  let hops := a.hops.map fun (s, l, t) => (shownState s, l, shownState t)
  -- A client leads to its routes from the operation at the start, and people see one operation.
  let leads := Std.HashSet.ofList (hops.map (·.1))
  -- One link can lead on in the program of the start and in another one.
  let hops := (if asked.query.wires.length == w.config.wires.length then hops else unique hops).map fun (s, l, t) => ⟨s, l, t⟩
  let plain (s : State) := { s with point := cutOff own s.point }
  let alone := ask (a.strong (!ofLibrary ·) holes) asked.query asked.starts
  return { start, back, answer := a.seen holes, hops, doubts := unique (holes.map (·.why)), given := givenOf a
           stuck := unique ((a.stuck fun s => must.contains (plain s).point && !leads.contains (shownState s) && !(back && overHttp s.name)).map plain), note := w.note start back holes.isEmpty
           only := fun ok => (ask (a.strong ok) asked.query asked.starts).map (·.seen [])
           ruleOf := w.ruleOf, aside := w.unresolved, resolves := w.resolvers start.name (a.states.map (·.name)), why := w.why, itself := alone.map fun b => b.seen b.holes
           itselfResolves := (alone.map fun b => w.resolvers start.name (b.states.map (·.name))).getD [], main := (w.config.points.filter (·.main)).map (·.name) }

/-- The answer with how sure each link is, and not each name. -/
def Walked.withGrades (a : Walked) (w : Wired) (writes : Link → Bool) : Walked :=
  let grades := w.grades a.start (a.hops.map (·.link)) writes
  { a with grade := fun l => if ofLibrary l then .given else grades.getD l .wide }

/-- The answer with how sure each name is. -/
def Walked.judged (a : Walked) (w : Wired) (writes : Link → Bool) : Walked :=
  let a := a.withGrades w writes
  { a with written := a.only (a.grade · == .written), fits := a.only fun l => (a.grade l).rank ≤ Book.Grade.fits.rank }

/-- What the code comes to by itself, as an answer of its own: without a step that only a library can take, and with the holes that are met so. -/
def Walked.alone (w : Walked) : Walked := match w.itself with
  | none => w
  | some x =>
    let has (s : State) := x.marks.contains (shownState s)
    { w with answer := x, hops := w.hops.filter fun h => !ofLibrary h.link && has h.before, doubts := unique (x.holes.map (·.why)), stuck := w.stuck.filter has, resolves := w.itselfResolves }

/-- The surest walk that has this, and how sure it is. -/
def Walked.best (w : Walked) (s : State) : Book.Grade × Seen :=
  let has (x : Option Seen) := x.filter (·.marks.contains s)
  match has w.written, has w.fits, has w.itself with
  | some x, _, _ => (.written, x)
  | none, some x, _ => (.fits, x)
  | none, none, some x => (.wide, x)
  | none, none, none => (.given, w.answer)

end Cli
