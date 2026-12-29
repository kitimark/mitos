module

public import Needs
public import DeriveProofs

/-! # What a registered name needs in order to act -/

public section

open Lean

namespace Acts

/-- `n` acts if `xs` can be in a term, by what is written down for `acting`. -/
def Asks (a : Acts) (n : Name) : List Name → Prop
  | [] => n ∈ a.always
  | x :: xs => (n, xs) ∈ a.first.getD x []

theorem asks_need (a : Acts) (n : Name) (xs) : (a.need n xs).Asks n xs := by
  cases xs <;> simp [need, Asks]

theorem Asks.need {a : Acts} {n : Name} {xs} (h : a.Asks n xs) (m ys) : (a.need m ys).Asks n xs := by
  cases ys <;> cases xs <;> simp_all [Acts.need, Asks, Std.HashMap.getD_insert]
  split <;> simp_all

theorem Asks.fold {a : Acts} {n : Name} {xs} (h : a.Asks n xs) (m) (l : List (List Name)) : (l.foldl (·.need m) a).Asks n xs := by
  induction l generalizing a with
  | nil => exact h
  | cons y l ih => exact ih (h.need m y)

theorem asks_fold (a : Acts) (n : Name) {xs} {l : List (List Name)} (h : xs ∈ l) : (l.foldl (·.need n) a).Asks n xs := by
  induction l generalizing a with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact (asks_need a n _).fold n l
    · exact ih _ h

/-- Whatever `needs` says of a name is asked for, or the name always acts. -/
theorem asks_index (a : Acts) {n : Name} {needs} {xs} (hn : a.needs[n]? = some needs) (hx : xs ∈ needs) :
    a.index.Asks n xs ∨ a.index.Asks n [] := by
  have hn : (n, needs) ∈ a.needs.toList := by simpa using hn
  unfold index
  suffices ∀ (l : List (Name × List (List Name))) (b : Acts), ((n, needs) ∈ l ∨ b.Asks n xs ∨ b.Asks n []) →
      let c := l.foldl (fun a (n, needs) => if needs.contains [] then a.need n [] else needs.eraseDups.foldl (·.need n) a) b
      c.Asks n xs ∨ c.Asks n [] from this _ _ (.inl hn)
  intro l
  induction l with
  | nil => intro b h; simpa using h
  | cons r l ih =>
    intro b h
    refine ih _ ?_
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · refine .inr ?_
        dsimp only
        split
        · exact .inr (asks_need b n [])
        · exact .inl (asks_fold b n (by simpa using hx))
      · exact .inl h
    · refine .inr ?_
      dsimp only
      split
      · exact h.imp (·.need _ _) (·.need _ _)
      · exact h.imp (·.fold _ _) (·.fold _ _)

end Acts

/-- A name that is registered acts in a source as soon as all names of one of its `needs` can be in a term there. `l` can be any
finite list of what the rules give. -/
theorem acts_of_needs (a : Acts) {can here : Name → Bool} {start more : List Name} {fuel : Nat} {all : List Fact}
    (hall : ∀ x, Derives (a.index.rules can here) (a.index.start can here start more) x → x ∈ all) (hf : all.length ≤ fuel)
    {n : Name} {needs xs} (hn : a.needs[n]? = some needs) (hx : xs ∈ needs) (hh : here n = true)
    (ht : ∀ x ∈ xs, .term x ∈ derive (a.index.rules can here) fuel (a.index.start can here start more)) :
    .act n ∈ derive (a.index.rules can here) fuel (a.index.start can here start more) := by
  simp only [mem_derive hall hf] at *
  have always (h : a.index.Asks n []) : Derives (a.index.rules can here) (a.index.start can here start more) (.act n) := by
    refine .start ?_
    unfold Acts.start
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨n, List.mem_filter.2 ⟨h, hh⟩, by simp⟩)
  rcases a.asks_index hn hx with h | h
  · cases xs with
    | nil => exact always h
    | cons x xs =>
      refine .rule (ht x (by simp)) (others := xs.map .term) ?_ (by simpa using fun z hz => ht z (by simp [hz]))
      unfold Acts.rules
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨(n, xs), List.mem_filter.2 ⟨h, hh⟩, by simp⟩)
  · exact always h

#print axioms acts_of_needs
