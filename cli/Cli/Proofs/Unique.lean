module

public import Cli.Found.Basic
import all Cli.Found.Basic

public section

namespace Cli
open Std

/-- `unique` drops nothing but copies. -/
theorem mem_unique {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] {xs : List α} {x : α} : x ∈ unique xs ↔ x ∈ xs := by
  suffices h : ∀ (seen : HashSet α) (out : Array α), (∀ y, y ∈ seen ↔ y ∈ out) →
      (x ∈ (xs.foldl (fun (seen, out) x => if seen.contains x then (seen, out) else (seen.insert x, out.push x)) (seen, out)).2 ↔ x ∈ out ∨ x ∈ xs) by
    simpa [unique] using h ∅ #[] (by simp)
  induction xs with
  | nil => simp
  | cons y ys ih =>
    intro seen out hs
    simp only [List.foldl_cons]
    split
    · next hc => rw [ih _ _ hs]; have := (hs y).1 (by simpa using hc); grind
    · rw [ih _ _ (by simp [hs]; grind)]; grind

end Cli
