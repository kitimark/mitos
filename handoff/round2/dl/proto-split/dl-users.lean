module
public import Cli.Direct
public import Cli.Homes
public section
/-!
# Prototype: `mitos uses` prints each user that the proved list has (`Cli/Step.lean`)

The same text as in `Wired.direct` (174 to 184), as functions. `Answer.steps` has every step (`steps_all`). What is printed is less:
a user is there once for each line, a declaration that only uses its own parts is left out, and so is a function without a name
that is on the line of the one around it.
-/
namespace Cli
open Mitos Std

def users (whole : State → State) (start : State) (starts : List State) (steps : List (State × Link × State)) : List Hop :=
  (steps.foldl (init := ((∅ : HashSet (State × String)), #[])) fun (seen, out) (s, l, t) =>
    let (s, t) := (shownState s, whole (shownState t))
    if seen.contains (t, l.at_) || t == whole start && starts.contains s then (seen, out) else (seen.insert (t, l.at_), out.push (⟨s, l, t⟩ : Hop))).2.toList

theorem users_all {whole start starts steps} {s t : State} {l : Link} (h : (s, l, t) ∈ steps) :
    (whole (shownState t) = whole start ∧ shownState s ∈ starts) ∨
    ∃ u ∈ users whole start starts steps, u.after = whole (shownState t) ∧ u.link.at_ = l.at_ := by
  suffices key : ∀ (seen : HashSet (State × String)) (out : Array Hop), (∀ x ∈ seen, ∃ u ∈ out, u.after = x.1 ∧ u.link.at_ = x.2) →
      let r := steps.foldl (init := (seen, out)) fun (seen, out) (s, l, t) =>
        let (s, t) := (shownState s, whole (shownState t))
        if seen.contains (t, l.at_) || t == whole start && starts.contains s then (seen, out) else (seen.insert (t, l.at_), out.push (⟨s, l, t⟩ : Hop))
      (∀ u ∈ out, u ∈ r.2) ∧ ((whole (shownState t) = whole start ∧ shownState s ∈ starts) ∨ ∃ u ∈ r.2, u.after = whole (shownState t) ∧ u.link.at_ = l.at_) by
    simpa [users] using (key ∅ #[] (by simp)).2
  induction steps with
  | nil => cases h
  | cons x xs ih =>
    intro seen out hs
    obtain ⟨s', l', t'⟩ := x
    simp only [List.foldl_cons]
    have keeps : ∀ (xs : List (State × Link × State)) (seen : HashSet (State × String)) (out : Array Hop), ∀ u ∈ out,
        u ∈ (xs.foldl (init := (seen, out)) fun (seen, out) (s, l, t) =>
          let (s, t) := (shownState s, whole (shownState t))
          if seen.contains (t, l.at_) || t == whole start && starts.contains s then (seen, out) else (seen.insert (t, l.at_), out.push (⟨s, l, t⟩ : Hop))).2 := by
      intro xs
      induction xs with
      | nil => intro _ _ u hu; exact hu
      | cons y ys ih =>
        intro seen out u hu
        simp only [List.foldl_cons]
        split
        · exact ih _ _ u hu
        · exact ih _ _ u (Array.mem_push_of_mem _ hu)
    split
    · next hc =>
      refine ⟨keeps xs seen out, ?_⟩
      rcases List.mem_cons.1 h with h | h
      · cases h
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
        rcases hc with hc | hc
        · obtain ⟨u, hu, h1⟩ := hs _ (HashSet.mem_iff_contains.2 hc)
          exact .inr ⟨u, keeps xs seen out u hu, h1⟩
        · exact .inl hc
      · exact (ih h seen out hs).2
    · refine ⟨fun u hu => keeps xs _ _ u (Array.mem_push_of_mem _ hu), ?_⟩
      rcases List.mem_cons.1 h with h | h
      · cases h
        exact .inr ⟨_, keeps xs _ _ _ Array.mem_push_self, rfl, rfl⟩
      · refine (ih h _ _ fun x hx => ?_).2
        rcases HashSet.mem_insert.1 hx with hx | hx
        · cases eq_of_beq hx; exact ⟨_, Array.mem_push_self, rfl, rfl⟩
        · obtain ⟨u, hu, h1⟩ := hs x hx; exact ⟨u, Array.mem_push_of_mem _ hu, h1⟩

/-- info: 'Cli.users_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms users_all
end Cli
