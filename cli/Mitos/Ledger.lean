module

public import Std.Data.HashMap
public import Std.Data.HashSet

@[expose] public section

/-!
# The ledger: links that somebody found, and holes where links can be missing

A name is one string. A hole is two sets of names: a missed link goes from the one to the other.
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

/-! ### Links that a person wrote -/

/-- A link that somebody wrote by hand can name what is not there. Then the link that was meant is unknown at that
end, and is a hole. `known` is the names that the reader of that kind of thing listed. -/
def Link.slip (known : End → Name → Bool) (why : String) (l : Link) : Option Hole :=
  let side (e : End) : Region := if known e (l.near e) then .name (l.near e) else .any
  if known .src l.src && known .dst l.dst then none else some ⟨l.rel, side .src, side .dst, why⟩

/-- Whatever was meant is under the hole, as long as the ends that are known were right. -/
theorem Link.slip_covers {known : End → Name → Bool} {why : String} {l meant : Link} {h : Hole} {g : Groups}
    (hs : l.slip known why = some h) (hr : meant.rel = l.rel) (h1 : known .src l.src = true → meant.src = l.src)
    (h2 : known .dst l.dst = true → meant.dst = l.dst) : h.covers g meant = true := by
  unfold Link.slip at hs
  split at hs
  · cases hs
  · cases hs
    cases ha : known .src l.src <;> cases hb : known .dst l.dst <;> simp_all [Hole.covers, Region.has, Link.near]

/-- A link is let through only if both of its names are known. -/
theorem Link.slip_none {known : End → Name → Bool} {why : String} {l : Link} :
    l.slip known why = none ↔ known .src l.src = true ∧ known .dst l.dst = true := by
  simp [Link.slip]

/-! ### What is trusted -/

/-- What is true in the code. -/
abbrev World := Link → Prop

/-- **The trusted sentence**, for one part: it tells the truth about its unit. -/
def Part.True (g : Groups) (p : Part) (W : World) : Prop :=
  ∀ l, W l → l.rel ∈ p.read → l ∈ p.links ∨ ∃ h ∈ p.holes, h.covers g l = true

/-- Each true link of these relations is in the ledger or under a hole. -/
def Accounted (L : Ledger) (rels : List String) (W : World) : Prop :=
  ∀ l, W l → l.rel ∈ rels → l ∈ L.links ∨ ∃ h ∈ L.holes rels, h.covers L.inGroup l = true

theorem Accounted.mono {L : Ledger} {rs rs' : List String} {W : World} (hr : ∀ r ∈ rs', r ∈ rs) (ha : Accounted L rs W) :
    Accounted L rs' W := by
  intro l hl h
  refine (ha l hl (hr _ h)).imp id fun ⟨o, ho, hc⟩ => ⟨o, ?_, hc⟩
  have hrel : o.rel = l.rel := by simp only [Hole.covers, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.1
  simp only [Ledger.holes, Ledger.silent, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at ho ⊢
  refine ho.imp id ?_
  rintro ⟨u, hu, r, ⟨-, hn⟩, rfl⟩
  exact ⟨u, hu, r, ⟨by simpa [← hrel] using h, hn⟩, rfl⟩

/-- The parts that read one of these relations. Nobody has to trust the others. -/
def Ledger.given (L : Ledger) (rels : List String) : List Part := L.parts.filter fun p => p.read.any rels.contains

/-- `W u` is what is true in the unit `u`. -/
theorem Ledger.accounted (L : Ledger) (rels : List String) (W : String → World)
    (ht : ∀ p ∈ L.given rels, p.True L.inGroup (W p.unit)) :
    Accounted L rels fun l => ∃ u ∈ L.units, W u l := by
  rintro l ⟨u, hu, hl⟩ hr
  cases hf : L.parts.find? (fun p => p.unit == u && p.read.contains l.rel) with
  | some p =>
    have hp := List.mem_of_find?_eq_some hf
    have := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at this
    have hg : p ∈ L.given rels := List.mem_filter.2 ⟨hp, List.any_eq_true.2 ⟨_, this.2, List.contains_iff_mem.2 hr⟩⟩
    rcases ht p hg l (this.1 ▸ hl) this.2 with h | ⟨h, hh, hc⟩
    · exact .inl (List.mem_flatMap.2 ⟨p, hp, h⟩)
    · exact .inr ⟨h, List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, hh⟩), hc⟩
  | none =>
    refine .inr ⟨{ rel := l.rel, why := s!"nobody read `{l.rel}` in {u}" }, List.mem_append_right _ ?_,
      by simp [Hole.covers, Region.has]⟩
    refine List.mem_flatMap.2 ⟨u, hu, List.mem_map.2 ⟨l.rel, List.mem_filter.2 ⟨hr, ?_⟩, rfl⟩⟩
    rw [Bool.not_eq_true', List.any_eq_false]
    exact List.find?_eq_none.1 hf

end Mitos
