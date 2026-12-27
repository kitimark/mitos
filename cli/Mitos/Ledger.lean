module

@[expose] public section

/-!
# The ledger: links that readers found, and what they could not read
-/

set_option autoImplicit false

namespace Mitos

/-- What a link joins: a function, a wire operation, a module, a CI lane. Its parts are compared whole. -/
abbrev Name := List String

/-- Where a reader saw a link. Line 0 is the whole file. -/
structure Place where
  path : String
  line : Nat := 0
  deriving DecidableEq, Hashable, Repr

/-- One fact. `unit` is what the reader was run on, such as one Lake package or one Go build. -/
structure Link where
  unit : String
  rel : String
  src : Name
  dst : Name
  place : Place
  reader : String
  deriving DecidableEq, Hashable, Repr

/-- The end of a link that a lookup already has. -/
inductive End where
  | src | dst
  deriving DecidableEq, Hashable, Repr

def Link.near (l : Link) : End → Name
  | .src => l.src | .dst => l.dst

def Link.far (l : Link) : End → Name
  | .src => l.dst | .dst => l.src

/-- The only kind of lookup: every link of a relation with this name at this end. -/
structure Ask where
  rel : String
  given : End
  name : Name
  deriving DecidableEq, Hashable, Repr

def Link.fits (l : Link) (a : Ask) : Bool := l.rel == a.rel && l.near a.given == a.name

/-- Links that the reader may have missed. An end that is `none` can be any name. -/
structure Hole where
  src : Option Name := none
  dst : Option Name := none
  why : String
  deriving DecidableEq, Repr

def Hole.end (h : Hole) : End → Option Name
  | .src => h.src | .dst => h.dst

def Hole.covers (h : Hole) (l : Link) : Bool := h.src.all (· == l.src) && h.dst.all (· == l.dst)

def Hole.touches (h : Hole) (a : Ask) : Bool := (h.end a.given).all (· == a.name)

/-- Who stands behind a report. A model may add links and may never close a question. -/
inductive Maker where
  | tool | text | person | model
  deriving DecidableEq, Repr

/-- "I read `rel` in `unit` from these inputs. Every link is in the ledger or under one of my holes."
That sentence is trusted, and tests check it. -/
structure Report where
  unit : String
  rel : String
  /-- Each reader behind this report. An answer names them. -/
  readers : List String
  maker : Maker
  holes : List Hole := []
  deriving DecidableEq, Repr

/-- `units` is what an answer is about. A relation that nobody reported on in one of them is a hole. A Go
build has no Lean imports, and that too has to be said. -/
structure Ledger where
  units : List String
  reports : List Report
  links : List Link

def Ledger.report? (L : Ledger) (unit rel : String) : Option Report :=
  L.reports.find? fun p => p.unit == unit && p.rel == rel && p.maker != .model

/-- Why a lookup may lack a link. `hole := none` means that nobody read this relation in this unit. -/
structure Doubt where
  unit : String
  rel : String
  hole : Option Hole
  deriving DecidableEq, Repr

def Ledger.doubts (L : Ledger) (a : Ask) : List Doubt :=
  L.units.flatMap fun u =>
    match L.report? u a.rel with
    | none => [⟨u, a.rel, none⟩]
    | some p => (p.holes.filter (·.touches a)).map fun h => ⟨u, a.rel, some h⟩

end Mitos
