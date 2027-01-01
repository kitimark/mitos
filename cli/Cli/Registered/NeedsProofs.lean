module

public import Cli.Registered.Needs
public import Cli.Registered.DeriveProofs

/-!
# No registered name is missed

`Project.acting` of the reader for Lean says which names can act in a source that does not write them. If it leaves one out, an answer
says that nothing can be missing, and is wrong. `acts_of_needs` is about the function that the reader runs.
-/

set_option autoImplicit false

public section

namespace Registered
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
theorem asks_order (a : Acts) {n : Name} {needs} {xs} (hn : a.needs[n]? = some needs) (hx : xs ∈ needs) :
    a.order.Asks n xs ∨ a.order.Asks n [] := by
  have hn : (n, needs) ∈ a.needs.toList := by simpa using hn
  unfold order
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

/-- The names of the facts. -/
def factsOf (ns : List Name) : List Fact := ns.flatMap fun n => [.act n, .term n, .ran n]

theorem length_factsOf (ns : List Name) : (factsOf ns).length = 3 * ns.length := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [factsOf, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at *; omega

theorem mem_factsOf {ns : List Name} {x : Fact} :
    x ∈ factsOf ns ↔ (match x with | .act n | .term n | .ran n => n) ∈ ns := by
  cases x <;> simp [factsOf]

theorem mem_values {β : Type} {m : Std.HashMap Name (List β)} {n : Name} {x : β} (h : x ∈ m.getD n []) : x ∈ m.toList.flatMap (·.2) := by
  rw [Std.HashMap.getD_eq_getD_getElem?] at h
  cases e : m[n]? with
  | none => simp [e] at h
  | some l => exact List.mem_flatMap.2 ⟨(n, l), by simpa using e, by simpa [e] using h⟩

/-- The rules give only names that are counted. -/
theorem mem_all (a : Acts) {can here : Name → Bool} {start more : List Name} {x : Fact}
    (h : Derives (a.rules can here) (a.start can here start more) x) : x ∈ factsOf (a.all ++ start ++ more) := by
  have has {n q} (h : q ∈ a.has.getD n []) : q ∈ a.all := by simp only [all, List.mem_append]; exact .inl (.inl (.inr (mem_values h)))
  have quotes {n q} (h : q ∈ a.quotes.getD n []) : q ∈ a.all := by simp only [all, List.mem_append]; exact .inl (.inr (mem_values h))
  have writes {n q} (h : q ∈ a.writes.getD n []) : q ∈ a.all := by simp only [all, List.mem_append]; exact .inr (mem_values h)
  have first {n m xs} (h : (m, xs) ∈ a.first.getD n []) : m ∈ a.all := by
    simp only [all, List.mem_append]
    refine .inl (.inl (.inl (.inr ?_)))
    obtain ⟨p, hp, hm⟩ := List.mem_flatMap.1 (mem_values h)
    exact List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨_, hm, rfl⟩⟩
  have always {n} (h : n ∈ a.always) : n ∈ a.all := by simp only [all, List.mem_append]; exact .inl (.inl (.inl (.inl h)))
  rw [mem_factsOf]
  simp only [List.mem_append]
  induction h with
  | start h =>
    simp only [Acts.start, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap] at h
    rcases h with (⟨n, ⟨h, _⟩, rfl⟩ | ⟨n, ⟨h, _⟩, rfl⟩) | ⟨n, ⟨h, _⟩, hx⟩
    · exact h.elim (fun h => .inl (.inr h)) .inr
    · exact .inr h
    · have := always h
      split at hx <;> simp at hx <;> rcases hx with rfl | rfl <;> exact .inl (.inl this)
  | @rule x y others _ hr _ hx _ =>
    cases x with
    | act n => simp [Acts.rules] at hr
    | term n =>
      simp only [Acts.rules, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap] at hr
      rcases hr with e | ⟨q, ⟨h, _⟩, e⟩ | ⟨⟨m, xs⟩, ⟨h, _⟩, e⟩
      · cases e; exact hx
      · cases e; exact .inl (.inl (has h))
      · have := first h
        simp at e
        rcases e with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact .inl (.inl this)
    | ran n =>
      simp only [Acts.rules, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap] at hr
      rcases hr with ⟨q, ⟨h, _⟩, e⟩ | ⟨q, ⟨h, _⟩, e⟩
      · cases e; exact .inl (.inl (has h))
      · have := h.elim quotes writes
        simp at e
        rcases e with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact .inl (.inl this)

/-- What the reader knows of a source is exactly what the rules give. -/
theorem mem_facts (a : Acts) {can here : Name → Bool} {start more : List Name} {x : Fact} :
    x ∈ a.index.facts can here start more ↔ Derives (a.order.rules can here) (a.order.start can here start more) x := by
  have hall : ∀ y, Derives (a.order.rules can here) (a.order.start can here start more) y → y ∈ factsOf (a.order.all ++ start ++ more) :=
    fun _ => a.order.mem_all
  exact mem_derive hall (by simp [length_factsOf, index, Nat.add_assoc]) x

/-- **What the reader keeps for all declarations of a source loses nothing and adds nothing.** -/
theorem mem_after (a : Acts) {can here : Name → Bool} {start more : List Name} {x : Fact} :
    x ∈ a.index.after can here (a.index.before can here) start more ↔ x ∈ a.index.facts can here start more := by
  have hall (start more : List Name) : ∀ y, Derives (a.order.rules can here) (a.order.start can here start more) y → y ∈ factsOf (a.order.all ++ start ++ more) :=
    fun _ => a.order.mem_all
  -- The order in which the facts start does not matter.
  have swap {S T : List Fact} (h : ∀ y, y ∈ S ↔ y ∈ T) (y) : Derives (a.order.rules can here) S y ↔ Derives (a.order.rules can here) T y :=
    ⟨.mono fun _ => (h _).1, .mono fun _ => (h _).2⟩
  have same (y : Fact) : y ∈ a.order.start can here [] [] ++ (((start ++ more).filter can).map .term ++ (more.filter can).map .act) ↔
      y ∈ a.order.start can here start more := by
    simp only [Acts.start, List.append_nil, List.filter_nil, List.map_nil, List.nil_append, List.mem_append]
    exact Or.comm
  rw [mem_facts, ← swap same]
  exact mem_add (ended_begin (hall [] []) (by simp [length_factsOf, index])) (fun y hy => hall start more y ((swap same y).1 hy))
    (by simp [length_factsOf, index, Nat.add_assoc]) x

/-- **What the reader keeps for the whole project, and what is new in one declaration, are together all that is known there.** -/
theorem mem_also (a : Acts) {can here : Name → Bool} {start more : List Name} {x : Fact} :
    (x ∈ (a.index.before can here).known ∨ x ∈ a.index.also can here (a.index.before can here) start more) ↔ x ∈ a.index.facts can here start more := by
  have hall (start more : List Name) : ∀ y, Derives (a.order.rules can here) (a.order.start can here start more) y → y ∈ factsOf (a.order.all ++ start ++ more) :=
    fun _ => a.order.mem_all
  have swap {S T : List Fact} (h : ∀ y, y ∈ S ↔ y ∈ T) (y) : Derives (a.order.rules can here) S y ↔ Derives (a.order.rules can here) T y :=
    ⟨.mono fun _ => (h _).1, .mono fun _ => (h _).2⟩
  have same (y : Fact) : y ∈ a.order.start can here [] [] ++ (((start ++ more).filter can).map .term ++ (more.filter can).map .act) ↔
      y ∈ a.order.start can here start more := by
    simp only [Acts.start, List.append_nil, List.filter_nil, List.map_nil, List.nil_append, List.mem_append]
    exact Or.comm
  rw [mem_facts, ← swap same]
  exact Registered.mem_also (ended_begin (hall [] []) (by simp [length_factsOf, index])) (fun y hy => hall start more y ((swap same y).1 hy))
    (by simp [length_factsOf, index, Nat.add_assoc]) x

end Acts

/-- A registered name acts in a source as soon as all names of one of its `needs` can be in a term there. -/
theorem acts_of_needs (a : Acts) {can here : Name → Bool} {start more : List Name} {n : Name} {needs xs}
    (hn : a.needs[n]? = some needs) (hx : xs ∈ needs) (hh : here n = true)
    (ht : ∀ x ∈ xs, .term x ∈ a.index.facts can here start more) : n ∈ a.index.acting can here start more := by
  suffices .act n ∈ a.index.facts can here start more from
    List.mem_filterMap.2 ⟨.act n, by simpa using this, rfl⟩
  simp only [Acts.mem_facts] at *
  have always (h : a.order.Asks n []) : Derives (a.order.rules can here) (a.order.start can here start more) (.act n) := by
    refine .start ?_
    unfold Acts.start
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨n, List.mem_filter.2 ⟨h, hh⟩, by simp⟩)
  rcases a.asks_order hn hx with h | h
  · cases xs with
    | nil => exact always h
    | cons x xs =>
      refine .rule (ht x (by simp)) (others := xs.map .term) ?_ (by simpa using fun z hz => ht z (by simp [hz]))
      unfold Acts.rules
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨(n, xs), List.mem_filter.2 ⟨h, hh⟩, by simp⟩)
  · exact always h

end Registered
