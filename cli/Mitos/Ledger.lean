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

/-- Links that the reader may have missed. An end that is `none` can be any name. `among` limits the far end to one
group of names: a file can only use what it can import. The ledger knows who is in a group. -/
structure Hole where
  src : Option Name := none
  dst : Option Name := none
  why : String
  among : Option String := none
  deriving DecidableEq, Hashable, Repr

/-- Which names are in a group. -/
abbrev Groups := String → Name → Bool

def Hole.allows (h : Hole) (g : Groups) (dst : Name) : Bool := h.dst.all (· == dst) && h.among.all (g · dst)

def Hole.covers (h : Hole) (g : Groups) (l : Link) : Bool := h.src.all (· == l.src) && h.allows g l.dst

def Hole.touches (h : Hole) (g : Groups) (a : Ask) : Bool :=
  match a.given with
  | .src => h.src.all (· == a.name)
  | .dst => h.allows g a.name

/-- A link that somebody wrote by hand can name what is not there. Then the link that was meant is unknown at that
end, and is a hole. `known` is the names that the reader of that kind of thing listed. -/
def Link.slip (known : End → Name → Bool) (why : String) (l : Link) : Option Hole :=
  if known .src l.src && known .dst l.dst then none
  else some ⟨if known .src l.src then some l.src else none, if known .dst l.dst then some l.dst else none, why, none⟩

/-- Whatever was meant is under the hole, as long as the ends that are known were right. -/
theorem Link.slip_covers {known : End → Name → Bool} {why : String} {l meant : Link} {h : Hole} {g : Groups}
    (hs : l.slip known why = some h) (h1 : known .src l.src = true → meant.src = l.src)
    (h2 : known .dst l.dst = true → meant.dst = l.dst) : h.covers g meant = true := by
  unfold Link.slip at hs
  split at hs
  · cases hs
  · cases hs
    cases ha : known .src l.src <;> cases hb : known .dst l.dst <;> simp_all [Hole.covers, Hole.allows]

/-- A link is let through only if both of its names are known. -/
theorem Link.slip_none {known : End → Name → Bool} {why : String} {l : Link} :
    l.slip known why = none ↔ known .src l.src = true ∧ known .dst l.dst = true := by
  simp [Link.slip]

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
  /-- A group that nobody described has every name. -/
  groups : Groups := fun _ _ => true

def Ledger.report? (L : Ledger) (unit rel : String) : Option Report :=
  L.reports.find? fun p => p.unit == unit && p.rel == rel && p.maker != .model

/-- Why a lookup may lack a link. `hole := none` means that nobody read this relation in this unit. -/
structure Doubt where
  unit : String
  rel : String
  hole : Option Hole
  deriving DecidableEq, Hashable, Repr

def Ledger.doubts (L : Ledger) (a : Ask) : List Doubt :=
  L.units.flatMap fun u =>
    match L.report? u a.rel with
    | none => [⟨u, a.rel, none⟩]
    | some p => (p.holes.filter (·.touches L.groups a)).map fun h => ⟨u, a.rel, some h⟩

/-- Each hole has a name that it can lead to. A hole that has none hides nothing, and should not be there. -/
def Ledger.Open (L : Ledger) : Prop := ∀ p ∈ L.reports, ∀ h ∈ p.holes, ∃ n, h.allows L.groups n = true

end Mitos
