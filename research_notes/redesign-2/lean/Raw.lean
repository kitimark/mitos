import CanBe
import Mitos.Search
import Lean.Data.Json
set_option autoImplicit false
/-! The boundaries: what a reader gives for one unit, what the join gives, and the first rule of the join as a part of today's ledger. -/
namespace Redesign
open Mitos

/-- Which rule made a link. An answer prints it, and `certainty` sorts by it. -/
inductive By where
  | written      -- the source names it, and the checker says what the name is. For Lean: it is in the term
  | fits         -- a type has each method of the interface, with the signature
  | flows        -- a value got there
  | decided      -- TypeScript's `isTypeAssignableTo` said so
  | row          -- a written row says that this library calls it
  | nameOnly     -- only the name of the method fits: a type parameter is open, or two shapes happen to be alike
  | general      -- the interface is one of a library that is not read, such as `fmt.Stringer`
  | interceptor
  | onlyTests    -- code that only a test imports, such as a mock
  | person       -- a [[link]] in mitos.toml
  deriving DecidableEq, Repr, Hashable

inductive Certainty where | written | fits | loose
  deriving DecidableEq, Repr

def By.certainty : By → Certainty
  | .written | .person => .written
  | .fits | .flows | .decided | .row => .fits
  | .nameOnly | .general | .interceptor | .onlyTests => .loose

/-- One thing that the reader asked the machine, with the hash of what it got. The key of a unit is to ask all of them again. -/
structure Asked where
  kind : String   -- "file", "folder", "command" or "variable". Something that is not there has the hash 0
  what : String
  hash : UInt64

/-- Whether the facts are of the text that is there now. -/
inductive Age where
  | now
  /-- The text could not be read as it is. These are the last facts that could, and `changed` is what is different since. -/
  | old (why : String) (changed : List String)

inductive Kind where
  /-- Here a link can be missing. It opens the answer. -/
  | gap
  /-- Here is none if a written sentence is right, such as "sort calls only Len, Less and Swap". The answer names it. -/
  | assumption
  deriving DecidableEq, Repr

structure Doubt where
  hole : Hole
  kind : Kind
  at_ : String

/-- The flow of functions in one unit. Places have names that all units agree on. The join gives them the numbers of `Flow.Facts`. -/
structure Moves where
  holds : List (Name × Name) := []
  copies : List (Name × Name) := []
  /-- the place that is called, arguments, results, the code around, where -/
  calls : List (Name × List (Option Name) × List (Option Name) × Name × String) := []
  /-- a function, and the places of its parameters and results that hold functions, with "shared" -/
  fns : List (Name × List (Option (Name × Bool)) × List (Option (Name × Bool))) := []

/-- What a front end gives for one unit: a Go package, a tsconfig.json, a module of Lean. -/
structure Raw where
  unit : String
  who : String
  read : List String
  asked : Array Asked := #[]
  age : Age := .now
  imports : List String := []
  links : List (Link × By) := []
  doubts : List Doubt := []
  -- Only Go gives these three. For TypeScript and Lean they are empty, and the join only puts the links together.
  types : List Ty := []
  asks : List Ask := []
  moves : Moves := {}

/-- What the join gives. `parts` is what the core reads today, unchanged. -/
structure Joined where
  parts : List Part
  by_ : Std.HashMap Link By := ∅
  assumed : List Hole := []

/-! ### The first rule of the join: a method fits an interface -/

/-- What is true of `can-be`: some type of the program has the interface, and this is its method. -/
def FitWorld (ts : List Ty) (qs : List Ask) (name : Nat → Name) : World := fun l =>
  l.rel = "can-be" ∧ l.at_ = "" ∧ ∃ q ∈ qs, l.src = name q.name ∧ ∃ f, CanBe ts q f ∧ l.dst = name f

def fitPart (ts : List Ty) (qs : List Ask) (name : Nat → Name) : Part :=
  let T := table ts
  { unit := "fits", who := ["the join"], read := ["can-be"]
    links := qs.flatMap fun q => (canBe T q).map fun f => ⟨"can-be", name q.name, name f, ""⟩ }

/-- **The links are exactly those**, and so the part is true in the sense of `Mitos/Ledger.lean`. -/
theorem fitPart_iff {ts : List Ty} {qs : List Ask} {name : Nat → Name} {l : Link} : l ∈ (fitPart ts qs name).links ↔ FitWorld ts qs name l := by
  simp only [fitPart, List.mem_flatMap, List.mem_map, canBe_iff, FitWorld]
  constructor
  · rintro ⟨q, hq, f, hf, rfl⟩; exact ⟨rfl, rfl, q, hq, rfl, f, hf, rfl⟩
  · rintro ⟨h1, h2, q, hq, h3, f, hf, h4⟩
    obtain ⟨_, _, _, _⟩ := l
    simp only at h1 h2 h3 h4; subst h1 h2 h3 h4
    exact ⟨q, hq, f, hf, rfl⟩

theorem fitPart_true {ts : List Ty} {qs : List Ask} {name : Nat → Name} (g : Groups) : (fitPart ts qs name).True g (FitWorld ts qs name) :=
  fun _ hl _ => .inl (fitPart_iff.2 hl)

/-- #1962: with the signature that a use of `It[int]` asks for, `B.Next` does not fit. 1: `func() int`, 2: `func() string`. -/
def ts62 : List Ty := [⟨10, false, [⟨0, 1, 100⟩]⟩, ⟨11, false, [⟨0, 2, 101⟩]⟩]
#guard canBe (table ts62) ⟨50, 0, false, [(0, 1)]⟩ == [100]
#guard (canBe (table ts62) ⟨50, 0, true, [(0, 0)]⟩).length == 2  -- inside of generic code only the name is left: `By.nameOnly`

/-! ### Each file is spoken for (#1896) -/

/-- `text` is `none` if the file could not be read as text. -/
def fileDoubt (told : String → Bool) (has : String → Bool) (f : String) (text : Option String) : Option Doubt :=
  if told f then none else match text with
  | none => some ⟨{ rel := "uses", src := .name f, why := s!"{f} is not read, and its text cannot be read either" }, .gap, f⟩
  | some t => if has t then some ⟨{ rel := "uses", src := .name f, why := s!"{f} is not read, and it has the word" }, .gap, f⟩ else none

theorem file_silent {told has : String → Bool} {f : String} {text : Option String} (h : fileDoubt told has f text = none) :
    told f = true ∨ ∃ t, text = some t ∧ has t = false := by
  unfold fileDoubt at h
  split at h
  · next ht => exact .inl ht
  · split at h
    · cases h
    · next t => split at h
                · cases h
                · next hn => exact .inr ⟨t, rfl, by simpa using hn⟩

/-! ### Signatures of the modules around it. They compile, and they have no body here. -/

/-- A row about a library: what it does with argument `param` of `fn`. A program that is run holds each row. -/
structure Row where
  fn : Name
  param : Nat
  calls : List String
  keeps : Bool := false

/-- The signatures as fields, so that no axiom is needed. -/
structure Modules where
  /-- pure, and all of it is Lean -/
  join : List Row → List Raw → Joined
  /-- The parts of one reader that hold for the files now, and the units that have to be read again. -/
  fresh : (root reader : String) → IO (List Raw × List String)
  /-- Start the reader for these units. A unit that it cannot read comes back as `Age.old`, or with gaps if there is nothing old. -/
  read : (root reader : String) → (again : List String) → IO (List Raw)
  /-- pure: from the join and the core's answers to the words -/
  say : Joined → State → (back : Bool) → (limit : Nat) → String × Lean.Json

#print axioms fitPart_iff
#print axioms fitPart_true
end Redesign
