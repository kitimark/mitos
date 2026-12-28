module

public import Mitos.Impl.Modules.Types
public import Std.Data.HashMap
public import Std.Data.HashSet

@[expose] public section

/-!
# The nodes that lead to one node, nearest first

This file holds the hash maps and sets of `Mitos.Impl.Modules`. Each `_eq` says what a function gives in
terms of lists, so a proof or a refutation rewrites with it once and computes. `known_eq` does so for the
set of files that `Mitos.Impl.Rules` keeps for a context.
-/

namespace Mitos.Impl.Modules

open Mitos.Modules (Step)

theorem known_eq (c : LeanProvider.Context) :
    Rules.LeanImport.known c = ⟨c, c.files.contains⟩ := by
  simp only [Rules.LeanImport.known, Std.HashSet.contains_ofList]

section
variable {κ ν : Type} [DecidableEq κ] [Hashable κ]

def setOf (l : List κ) : Ask κ Bool :=
  let s := Std.HashSet.ofList l
  { get := fun k => s.contains k }

theorem setOf_eq (l : List κ) : setOf l = { get := l.contains } := by
  simp only [setOf, Std.HashSet.contains_ofList]

/-- The first value of each key. -/
def dict (l : List (κ × ν)) : Ask κ (Option ν) :=
  let m : Std.HashMap κ ν := l.foldr (fun e m => m.insert e.1 e.2) {}
  { get := fun k => m[k]? }

theorem dict_eq (l : List (κ × ν)) : dict l = { get := fun k => l.lookup k } := by
  simp only [dict, Ask.mk.injEq, and_true]
  funext k
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨j, v⟩ := e
    simp only [List.foldr_cons, Std.HashMap.getElem?_insert, ih, List.lookup_cons]
    by_cases h : j = k
    · simp [h]
    · simp [h, show (k == j) = false by simpa using Ne.symm h]

/-- The values of each key, in their order. -/
def group (key : ν → κ) (l : List ν) : Ask κ (List ν) :=
  let m : Std.HashMap κ (List ν) := l.foldr (fun v m => m.insert (key v) (v :: m.getD (key v) [])) {}
  { get := fun k => m.getD k [] }

theorem group_eq (key : ν → κ) (l : List ν) : group key l = { get := fun k => l.filter (key · = k) } := by
  simp only [group, Ask.mk.injEq, and_true]
  funext k
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.foldr_cons, Std.HashMap.getD_insert, List.filter_cons, decide_eq_true_eq]
    by_cases h : key v = k
    · subst h; simp [ih]
    · simp [h, ih]

/-! ## New nodes -/

/-- Adds to `new` each member of a list that was not seen yet, once. -/
def fresh (seen : Std.HashSet κ) (new : List κ) : List κ → Std.HashSet κ × List κ
  | [] => (seen, new)
  | k :: ks => if seen.contains k then fresh seen new ks else fresh (seen.insert k) (k :: new) ks

/-- `fresh`, with the nodes seen before in the list `old`. -/
def freshIn (old new : List κ) : List κ → List κ
  | [] => new
  | k :: ks => if k ∈ old ∨ k ∈ new then freshIn old new ks else freshIn old (k :: new) ks

theorem fresh_eq {old : List κ} {seen : Std.HashSet κ} {new : List κ} (ks : List κ)
    (h : ∀ k, seen.contains k = true ↔ k ∈ old ∨ k ∈ new) :
    (fresh seen new ks).2 = freshIn old new ks ∧
      ∀ k, (fresh seen new ks).1.contains k = true ↔ k ∈ old ∨ k ∈ freshIn old new ks := by
  induction ks generalizing seen new with
  | nil => exact ⟨rfl, h⟩
  | cons k ks ih =>
    by_cases hk : k ∈ old ∨ k ∈ new
    · simpa only [fresh, freshIn, (h k).2 hk, hk, ite_true] using ih h
    · have hc : seen.contains k = false := by simpa using mt (h k).1 hk
      simp only [fresh, freshIn, hc, hk, ite_false, Bool.false_eq_true]
      refine ih fun j => ?_
      simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, h, List.mem_cons]
      rw [or_left_comm, eq_comm (a := k)]

/-- Each member of a list once. -/
def distinct (l : List κ) : List κ := (fresh {} [] l).2

theorem distinct_eq (l : List κ) : distinct l = freshIn [] [] l := (fresh_eq l (by simp)).1

end

/-! ## Rounds -/

section
variable {α : Type} [DecidableEq α] [Hashable α]

/-- Each round takes the nodes `front`, which are `d` steps away, and adds those that lead to them and
were not found before. `next` gives the nodes one step behind a node. The furthest are first. -/
def rounds (next : α → List α) : (fuel d : Nat) → Std.HashSet α → (front : List α) →
    List (α × Nat) → List (α × Nat)
  | 0, _, _, _, found => found
  | n + 1, d, seen, front, found =>
    let r := fresh seen [] (front.flatMap next)
    if r.2.isEmpty then found
    else rounds next n (d + 1) r.1 r.2 (r.2.map (·, d + 1) ++ found)

/-- `rounds`, with the nodes seen before read from the list. -/
def roundsIn (next : α → List α) : (fuel d : Nat) → (front : List α) → List (α × Nat) →
    List (α × Nat)
  | 0, _, _, found => found
  | n + 1, d, front, found =>
    let new := freshIn (found.map (·.1)) [] (front.flatMap next)
    if new.isEmpty then found else roundsIn next n (d + 1) new (new.map (·, d + 1) ++ found)

theorem rounds_eq (next : α → List α) (n d : Nat) {seen : Std.HashSet α} (front : List α)
    {found : List (α × Nat)} (h : ∀ y, seen.contains y = true ↔ y ∈ found.map (·.1)) :
    rounds next n d seen front found = roundsIn next n d front found := by
  induction n generalizing d seen front found with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h1, h2⟩ := fresh_eq (old := found.map (·.1)) (new := []) (front.flatMap next)
      fun k => by rw [h k]; simp only [List.not_mem_nil, or_false]
    simp only [rounds, roundsIn, h1]
    split
    · rfl
    · refine ih _ _ fun y => ?_
      rw [h2, List.map_append, List.mem_append, List.map_map]
      simp [Function.comp_def, or_comm]

/-- Each node that `x` affects over `ss`, with the length of its shortest route, the nearest first. Every
round finds a node, so there are no more rounds than steps. -/
def reach (ss : List (Step α)) (x : α) : List (α × Nat) :=
  let into := group (·.file) ss
  (rounds (fun y => (into.get y).map (·.user)) (ss.length + 1) 0 {} [x] []).reverse

theorem reach_eq (ss : List (Step α)) (x : α) : reach ss x =
    (roundsIn (fun y => (ss.filter (·.file = y)).map (·.user)) (ss.length + 1) 0 [x] []).reverse := by
  simp only [reach, group_eq]
  rw [rounds_eq _ _ _ _ (by simp)]

end

end Mitos.Impl.Modules
