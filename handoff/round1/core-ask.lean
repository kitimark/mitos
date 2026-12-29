module

import all Cli.Found
import all Cli.Wired
import all Cli.Ask
import Mitos.Search

/-!
# Prototype: `mitos ask A`, from the names that it prints as `given` to the list that it prints as `reached`

For the real `Wired.walk`, `Walked.reached` and `givenOf`.
-/

namespace Cli
open Mitos Std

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

/-- The question of `mitos ask`. -/
def Wired.query (w : Wired) (back : Bool) : Query := if back then Query.flip { wires := w.config.wires } else { wires := w.config.wires }

/-- **`mitos ask` never stops at its own check, and what a COMPLETE answer does not list, the code does not reach.** `T u` is what
is true in the unit `u`. Only two things are asked: each source that the answer names tells the truth, and so does each part that
nobody signs. -/
theorem Wired.walk_sound (w : Wired) (start : State) (back : Bool) : ∃ out : Walked, w.walk start back = pure out ∧
    (out.answer.complete = true → ∀ T : String → World,
      (∀ p ∈ w.graph.ledger.parts, (∃ who ∈ p.who, who ∈ out.given) → p.True w.graph.ledger.inGroup (T p.unit)) →
      (∀ p ∈ w.graph.ledger.parts, p.who = [] → p.True w.graph.ledger.inGroup (T p.unit)) →
      ∀ t, t ≠ start → t ∉ out.reached → ¬ Reach (w.query back) (fun l => ∃ u ∈ w.graph.ledger.units, T u l) [start] t) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (ask_isSome w.graph (w.query back) [start])
  unfold Wired.walk
  dsimp only
  rw [show ask w.graph (if back = true then Query.flip { wires := w.config.wires } else { wires := w.config.wires }) [start] = some a from ha]
  refine ⟨_, rfl, fun hc T hn hs t hne ht => a.true_of_given hc T (fun p hp => ?_) fun hm => ht ?_⟩
  · have hp' := (List.mem_filter.1 hp).1
    cases hw : p.who with
    | nil => exact hs p hp' hw
    | cons who _ => exact hn p hp' ⟨who, by simp [hw], mem_unique.2 (List.mem_flatMap.2 ⟨p, hp, by simp [hw]⟩)⟩
  · simp only [Walked.reached, List.mem_filter, bne_iff_ne]
    refine ⟨?_, hne⟩
    simp only [Answer.states, List.mem_map] at hm
    obtain ⟨x, hx, rfl⟩ := hm
    simp only [Answer.nearest, List.mem_map, List.mem_mergeSort]
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

end Cli

#print axioms Cli.Wired.walk_sound
