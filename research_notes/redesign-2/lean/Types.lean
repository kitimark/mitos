import Mitos.Answer
import Mitos.Find
import Std.Data.HashMap
open Mitos Std
namespace Design
inductive Grade  | written | fits | wide deriving Repr, BEq
inductive Effect | finds (g : Grade) | unless | opens deriving Repr, BEq
structure Rule where (id says : String) (effect : Effect) (next : String := "") (broke : List String := [])
inductive Asked
  | file (path : String) (hash : UInt64) | absent (path : String)
  | folder (path : String) (hash : UInt64) | command (run : List String) (dir : String) (hash : UInt64)
/-- Beside the core and not in it. A link without a rule is `written`. A hole without a rule `opens`. -/
structure More where
  rules : HashMap String Rule := ∅
  weak : HashMap (String × Name × Name) String := ∅
  gaps : List (Hole × String) := []
  asked : List Asked := []
def More.effect (m : More) (id : String) : Effect := (m.rules[id]?).elim .opens (·.effect)
def More.opens (m : More) (h : Hole) : Bool := match m.gaps.find? (·.1 == h) with
  | some (_, id) => m.effect id != .unless
  | none => true
inductive Missing | none | unless (gs : List Hole) | canBe (opens rest : List Hole)
def missing (m : More) (hs : List Hole) : Missing :=
  match hs.partition m.opens with
  | ([], []) => .none
  | ([], gs) => .unless gs
  | (os, gs) => .canBe os gs
/-- "none" is printed exactly if the walk met no hole. -/
theorem missing_none (m : More) (hs : List Hole) : missing m hs = .none ↔ hs = [] := by
  constructor
  · intro h
    unfold missing at h
    cases hs with
    | nil => rfl
    | cons x xs => cases hx : m.opens x <;> simp [List.partition_eq_filter_filter, hx] at h <;> split at h <;> simp_all
  · rintro rfl; rfl
#print axioms missing_none
/-- A relation counts as read only if at least one file was asked for. -/
def files (as : List Asked) : List String := as.filterMap fun | .file p _ => some p | _ => none
def honest (as : List Asked) (rels : List String) : List String := if (files as).isEmpty then [] else rels
#guard honest [.absent "a"] ["uses"] == [] && honest [.file "a.go" 0] ["uses"] == ["uses"]
end Design
