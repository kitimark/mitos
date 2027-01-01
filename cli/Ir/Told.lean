module

public import Ir.Basic
public import Cli.Found.Line
public import Std.Data.HashSet

public section

/-! # Links, holes and groups, and when they say of a link that it is there or can be missing -/

namespace Ir.Told
open Std

/-- The function that has this step. A site names it in `word`. -/
@[expose] def owner (shown : String → String) (c : Call) : String := shown c.site.word

@[expose] def link (unit rel a b at' : String) : Cli.Fact := .link unit ⟨rel, a, b, at'⟩
@[expose] def hole (unit rel : String) (src dst : Mitos.Region) (why : String) : Cli.Fact := .hole unit ⟨rel, src, dst, why⟩

@[expose] def once (xs : List String) : List String := (HashSet.ofList xs).toList
theorem mem_once {x : String} {xs} : x ∈ once xs ↔ x ∈ xs := by simp [once]
@[expose] def set (name : String) (ns : List String) : Cli.Fact := .group { name, names := some (once ns) }

@[expose] def func? : Step → Option Name | .is _ (.func f) => some f | _ => none
/-- Functions that some code uses as a value. -/
@[expose] def values (us : List Unit) : List Name := us.flatMap fun u => u.steps.filterMap func?

@[expose] def byHand : String := "functions that are used as a value, and methods"
@[expose] def byName (m : String) : String := "methods with the name " ++ m
@[expose] def byWord (w : String) : String := "names that end with " ++ w
/-- A set of names that this unit gives. -/
@[expose] def inSet (u s : String) : String := s!"{s} ({u})"
@[expose] def inUnit (u : String) : String := "the code of " ++ u

/-- A name is in this region, by the groups of these facts. -/
@[expose] def Covers (fs : List Cli.Fact) (r : Mitos.Region) (n : String) : Prop := match r with
  | .any => True
  | .name m => m = n
  | .group g => ∃ ns, .group { name := g, names := some ns } ∈ fs ∧ n ∈ ns

/-- The facts have this link, or a hole where it can be missing. -/
@[expose] def _root_.Ir.Told (fs : List Cli.Fact) (rel a b : String) : Prop :=
  (∃ u l, .link u l ∈ fs ∧ l.rel = rel ∧ l.src = a ∧ l.dst = b) ∨ ∃ u h, .hole u h ∈ fs ∧ h.rel = rel ∧ Covers fs h.src a ∧ Covers fs h.dst b

theorem told_link {fs u rel a b w} (h : link u rel a b w ∈ fs) : Told fs rel a b := .inl ⟨u, _, h, rfl, rfl, rfl⟩
theorem told_hole {fs u rel src dst w a b} (h : hole u rel src dst w ∈ fs) (ha : Covers fs src a) (hb : Covers fs dst b) : Told fs rel a b := .inr ⟨u, _, h, rfl, ha, hb⟩

end Ir.Told
