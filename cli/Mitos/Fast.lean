module

public import Std.Data.HashSet
public import Mitos.Answer

@[expose] public section

/-!
# The same answer, faster

`ask` looks through lists, which is easy to prove and slow for thousands of links. The program runs `askFast` in its
place. `ask_fast` proves that the two are equal, so all that is proved about `ask` holds for what runs.
-/

set_option autoImplicit false

namespace Mitos
open Std

section
variable {α : Type} [BEq α] [Hashable α] [LawfulBEq α]

def uniqueLoop : List α → List α → HashSet α → List α
  | [], out, _ => out.reverse
  | a :: as, out, seen => if seen.contains a then uniqueLoop as out seen else uniqueLoop as (a :: out) (seen.insert a)

/-- `eraseDups` with a hash set. -/
def unique (as : List α) : List α := uniqueLoop as [] ∅

theorem uniqueLoop_eq : ∀ (as out : List α) (seen : HashSet α), (∀ a, seen.contains a = out.contains a) →
    uniqueLoop as out seen = List.eraseDupsBy.loop (· == ·) as out
  | [], _, _, _ => rfl
  | a :: as, out, seen, h => by
    have he : out.any (a == ·) = seen.contains a := by rw [h, List.contains_eq_any_beq]
    simp only [uniqueLoop, List.eraseDupsBy.loop, he]
    split
    · next hs => simp only [hs]; exact uniqueLoop_eq as out seen h
    · next hs =>
      simp only [hs]
      refine uniqueLoop_eq as _ _ fun b => ?_
      rw [HashSet.contains_insert, h, List.contains_cons, BEq.comm]

theorem unique_eq (as : List α) : unique as = as.eraseDups :=
  uniqueLoop_eq as [] ∅ (by simp)

end

/-- `front ++ back.reverse` is what `search` calls `todo`. -/
def searchFast (I : Index) (T : Steps) : (fuel : Nat) → (front back : List State) → (seen : HashSet State) → List Hop
  | 0, _, _, _ => []
  | n + 1, front, back, seen =>
    match front, back with
    | [], [] => []
    | s :: front, back =>
      let hs := expand I T s
      let new := (unique (hs.map (·.after))).filter (!seen.contains ·)
      hs ++ searchFast I T n front (new.reverse ++ back) (seen.insertMany new)
    | [], b :: back =>
      match (b :: back).reverse with
      | [] => []
      | s :: front =>
        let hs := expand I T s
        let new := (unique (hs.map (·.after))).filter (!seen.contains ·)
        hs ++ searchFast I T n front new.reverse (seen.insertMany new)

theorem searchFast_eq {I : Index} {T : Steps} : ∀ (n : Nat) (front back : List State) (set : HashSet State)
    (seen : List State), (∀ s, set.contains s = seen.contains s) →
    searchFast I T n front back set = search I T n (front ++ back.reverse) seen
  | 0, _, _, _, _, _ => by simp [searchFast, search]
  | n + 1, front, back, set, seen, h => by
    have next : ∀ new : List State, ∀ s, (set.insertMany new).contains s = (seen ++ new).contains s := by
      intro new s
      rw [HashSet.contains_insertMany_list, h, Bool.eq_iff_iff]; simp
    have hf : (fun s => !set.contains s) = (fun s => !seen.contains s) := funext fun s => by rw [h]
    match front, back with
    | [], [] => simp [searchFast, search]
    | s :: front, back =>
      simp only [searchFast, search, List.cons_append, unique_eq, hf]
      rw [searchFast_eq n _ _ _ _ (next _)]
      simp
    | [], b :: back =>
      simp only [searchFast, List.nil_append]
      split
      · next hr => simp at hr
      · next s front hr =>
        rw [hr]
        simp only [search, unique_eq, hf]
        rw [searchFast_eq n _ _ _ _ (next _)]
        simp

def askFast (L : Ledger) (T : Steps) (start : State) (fuel : Nat := 10000) : Option Answer :=
  let I := index L.links
  let hs := searchFast I T fuel [start] [] (HashSet.ofList [start])
  let ss := unique (statesOf start hs)
  let all := HashSet.ofList hs
  some ⟨start, hs, ss.all fun s => (expand I T s).all all.contains, unique ((unique (asksOf T (statesOf start hs))).flatMap L.doubts)⟩

/-- The check of the search is left out, because it always passes (`search_passes`). -/
@[csimp] theorem ask_fast : @ask = @askFast := by
  funext L T start fuel
  have hs : searchFast (index L.links) T fuel [start] [] (HashSet.ofList [start]) = search (index L.links) T fuel [start] [start] := by
    rw [searchFast_eq _ _ _ _ [start] fun s => by rw [Bool.eq_iff_iff]; simp; exact eq_comm]
    simp
  have hg := search_grounded (I := index L.links) (T := T) fuel [start] [start] [start] fun _ h => h
  simp only [ask, askFast, hs, hg, ite_true, unique_eq, closed]
  congr 2
  rw [Bool.eq_iff_iff]
  simp [List.all_eq_true]

end Mitos
