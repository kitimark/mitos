module

public import Ir.Told
public import Cli.Found.Basic

public section

/-!
# What is done to the facts on their way from the program to the ledger

Each function here changes the facts, and has a theorem that nothing is lost by it.
-/

namespace Ir.Carry
open Mitos

/-- The name of a group, for the ones who were read together. -/
def owned (who g : String) : String := s!"{who}: {g}"
def ownedRegion (who : String) : Region → Region | .group g => .group (owned who g) | r => r

/-- **The groups of these facts are theirs alone.** Two languages that are read apart both have a group such as `functions that are used as a value, and methods`, each with its own
names. The ledger asks all who describe a group whether a name is in it (`Cli.Gathered.ledger`), so under one name nobody would be in both, and each hole there would hide nothing. -/
def own (who : String) (fs : List Cli.Fact) : List Cli.Fact := fs.map fun
  | .hole u h => .hole u { h with src := ownedRegion who h.src, dst := ownedRegion who h.dst }
  | .group g => .group { g with name := owned who g.name, of := g.of.map (owned who) }
  | f => f

/-- Two that were read apart have no group in common. No language has a `:` in its name. -/
theorem owned_apart {a b g k : String} (ha : ':' ∉ a.toList) (hb : ':' ∉ b.toList) (h : owned a g = owned b k) : a = b := by
  have h := congrArg (fun s : String => s.toList.takeWhile (· != ':')) h
  have head {x y : String} (hx : ':' ∉ x.toList) : (owned x y).toList.takeWhile (· != ':') = x.toList := by
    have e : (owned x y).toList = x.toList ++ ':' :: (' ' :: y.toList) := by simp [owned, toString]
    rw [e, List.takeWhile_append_of_pos (fun c hc => by simp only [bne_iff_ne, ne_eq]; rintro rfl; exact hx hc)]
    simp
  exact String.toList_inj.1 (by simpa only [head ha, head hb] using h)

theorem own_covers {who : String} {fs : List Cli.Fact} {r : Region} {n : String} (h : Told.Covers fs r n) : Told.Covers (own who fs) (ownedRegion who r) n := by
  cases r with
  | any => trivial
  | name _ => exact h
  | group g => obtain ⟨ns, hg, hn⟩ := h; exact ⟨ns, List.mem_map.2 ⟨_, hg, rfl⟩, hn⟩

/-- What the facts say of two names, they still say. -/
theorem own_told {who : String} {fs : List Cli.Fact} {rel a b : String} (h : Told fs rel a b) : Told (own who fs) rel a b := by
  rcases h with ⟨u, l, hl, h⟩ | ⟨u, o, ho, hr, ha, hb⟩
  · exact .inl ⟨u, l, List.mem_map.2 ⟨_, hl, rfl⟩, h⟩
  · exact .inr ⟨u, _, List.mem_map.2 ⟨_, ho, rfl⟩, hr, own_covers ha, own_covers hb⟩

/-- info: 'Ir.Carry.own_told' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms own_told

/-! ### A declaration of Lean is a thing of its own kind -/

/-- A function gets one of the other language from who calls it. -/
@[expose] def takesAcross : String := "takes across"

/-- As `can-be`, from one language to the other one. -/
@[expose] def fitsAcross : String := "can be across"

/-- The relation of a link, by whether each end is a declaration of Lean. A name that is none is code on both sides of it, also one that only the compiler of Lean made, or a walk
that came to it would not find what goes on from there. -/
def kindRel (rel : String) (from_ to : Bool) (box : Bool) : String :=
  if rel = "runs it" then (if to then Cli.runsLean else rel)
  else if rel = "uses" then match from_, to with | true, true => "runs" | true, false => "calls" | false, true => "calls Lean" | false, false => rel
  else if from_ = to ∨ box then rel
  else if rel = "takes" then takesAcross else if rel = "can-be" then fitsAcross else rel

/-- What the compiled code of a declaration runs is a relation of its own (`wiring/lean.toml`). A hole that is not at one name is at both kinds of thing. -/
def kinds (lean : String → Bool) (fs : List Cli.Fact) : List Cli.Fact := fs.flatMap fun
  | .link u l => [.link u { l with rel := kindRel l.rel (lean l.src) (lean l.dst) (l.dst.startsWith Cli.libraryHead) }]
  | .hole u h =>
    if h.rel = "runs it" then [.hole u h, .hole u { h with rel := Cli.runsLean }] else
    if h.rel = "uses" then (match h.src with | .name n => [.hole u { h with rel := if lean n then "runs" else h.rel }] | _ => [.hole u h, .hole u { h with rel := "runs" }]) else [.hole u h]
  | .name u rel n f note g s => [.name u (if lean n then "computes" else rel) n f note g s]
  | f => [f]

end Ir.Carry
