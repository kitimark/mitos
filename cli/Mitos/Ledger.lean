module

public import Std.Data.HashMap
public import Std.Data.HashSet

@[expose] public section

/-!
# The ledger: links that somebody found, and holes where links can be missing

A name is one string. A hole is two sets of names: a missed link goes from the one to the other.

This file and `Mitos.Walk` say what every answer means. There is no proof in them.
-/

namespace Mitos

abbrev Name := String

/-- The end of a link that a lookup already has. -/
inductive End where
  | src | dst
  deriving DecidableEq, Hashable, Repr

def End.other : End → End
  | .src => .dst | .dst => .src

/-- One fact. `at_` is where it was seen. -/
structure Link where
  rel : String
  src : Name
  dst : Name
  at_ : String := ""
  deriving DecidableEq, Hashable, Repr

def Link.near (l : Link) : End → Name
  | .src => l.src | .dst => l.dst

def Link.far (l : Link) (e : End) : Name := l.near e.other

/-- A set of names, as data. The ledger knows who is in a group, such as one package. -/
inductive Region where
  | any
  | name (n : Name)
  | group (g : String)
  deriving DecidableEq, Hashable, Repr

def Region.name? : Region → Option Name
  | .name n => some n
  | _ => none

/-- Which names are in a group. -/
abbrev Groups := String → Name → Bool

def Region.has (g : Groups) : Region → Name → Bool
  | .any, _ => true
  | .name m, n => m == n
  | .group k, n => g k n

/-- Links of `rel` from `src` to `dst` may be missing. -/
structure Hole where
  rel : String
  src : Region := .any
  dst : Region := .any
  why : String
  deriving DecidableEq, Hashable, Repr

def Hole.side (h : Hole) : End → Region
  | .src => h.src | .dst => h.dst

def Hole.covers (g : Groups) (h : Hole) (l : Link) : Bool :=
  h.rel == l.rel && h.src.has g l.src && h.dst.has g l.dst

/-- What one source says about one unit of the code, such as a package. A reader, an extension and `mitos.toml` all give
this. It is also what can be kept on disk. -/
structure Part where
  unit : String
  /-- Who says it. An answer names them. No one is named if there was nothing to read. -/
  who : List String := []
  /-- "I read these relations. Each link of them is in `links` or under one of my `holes`." -/
  read : List String := []
  links : List Link := []
  holes : List Hole := []

/-- `units` is all of the code. A unit that nobody speaks for is in it too. -/
structure Ledger where
  units : List String
  parts : List Part
  inGroup : Groups := fun _ _ => true

def Ledger.links (L : Ledger) : List Link := L.parts.flatMap (·.links)

/-- A relation that nobody read in a unit is a hole. -/
def Ledger.silent (L : Ledger) (rels : List String) : List Hole :=
  L.units.flatMap fun u => (rels.filter fun r => !L.parts.any fun p => p.unit == u && p.read.contains r).map fun r =>
    { rel := r, why := s!"nobody read `{r}` in {u}" }

/-- Where a link of these relations can be missing. -/
def Ledger.holes (L : Ledger) (rels : List String) : List Hole := L.parts.flatMap (·.holes) ++ L.silent rels

/-! ### What is trusted -/

/-- What is true in the code. -/
abbrev World := Link → Prop

/-- **The trusted sentence**, for one part: it tells the truth about its unit. -/
def Part.True (g : Groups) (p : Part) (W : World) : Prop :=
  ∀ l, W l → l.rel ∈ p.read → l ∈ p.links ∨ ∃ h ∈ p.holes, h.covers g l = true

/-- The parts that read one of these relations. Nobody has to trust the others. -/
def Ledger.given (L : Ledger) (rels : List String) : List Part := L.parts.filter fun p => p.read.any rels.contains

end Mitos
