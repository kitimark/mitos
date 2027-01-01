module

public import Cli.Route
import all Cli.Route

public section

/-!
# What it means that a client meets a route

An operation is a set of requests (`Op.takes`), and a server can take a few more for it (`Op.mayTake`). `Op.meets` compares the two sets, and never asks for a request.
The model of a request stands at `Request`. Not here: that a name says what the code does. That is trusted of a reader, and tested.

One thing is assumed of each `{}` of a client: at run time its value is not empty, and it has no `/`. A reader may write `{}` for a value that the code does not encode. With
`a/b` or nothing in it the request has another number of parts, and can come to a route that is called "no" here.
-/

namespace Cli.Route

theorem Seg.meets_iff {s t : Seg} : s.meets t = true ↔ ∃ x, s.takes x = true ∧ t.takes x = true := by
  cases s <;> cases t <;> simp [Seg.meets, Seg.takes]
  · exact ⟨Eq.symm, Eq.symm⟩
  · exact ⟨"a", by decide⟩

theorem Seg.within_iff {s t : Seg} : s.within t = true ↔ ∀ x, s.takes x = true → t.takes x = true := by
  cases s <;> cases t <;> simp [Seg.within, Seg.takes]
  · exact ⟨Eq.symm, Eq.symm⟩
  · next t =>
    by_cases h : t = "a"
    · exact ⟨"b", by decide, by simp [h]⟩
    · exact ⟨"a", by decide, h⟩

theorem Seg.some (s : Seg) : ∃ x, s.takes x = true := by
  cases s with
  | text s => exact ⟨s, by simp [Seg.takes]⟩
  | any => exact ⟨"a", by decide⟩

/-- No path is empty: something can be sent to it. -/
theorem Path.some (p : Path) : ∃ xs, p.takes xs = true := by
  induction p with
  | done => exact ⟨[], rfl⟩
  | many => exact ⟨[""], rfl⟩
  | part s p ih =>
    obtain ⟨x, hx⟩ := s.some
    obtain ⟨xs, h⟩ := ih
    exact ⟨x :: xs, by simp [Path.takes, hx, h]⟩

theorem Path.some_part {s : Seg} {p : Path} : ∃ x xs, (Path.part s p).takes (x :: xs) = true := by
  obtain ⟨_ | ⟨x, xs⟩, h⟩ := (Path.part s p).some
  · cases h
  · exact ⟨x, xs, h⟩

theorem Path.takes_nil {p : Path} : p.takes [] = true ↔ p = .done := by cases p <;> simp [Path.takes]

theorem Path.meets_iff {p q : Path} : p.meets q = true ↔ ∃ xs, p.takes xs = true ∧ q.takes xs = true := by
  induction p generalizing q with
  | done => cases q <;> simp [Path.meets, Path.takes]
  | many =>
    cases q with
    | done => simp [Path.meets, Path.takes]
    | many => simpa [Path.meets] using ⟨[""], by simp [Path.takes]⟩
    | part t q =>
      obtain ⟨x, xs, h⟩ := Path.some_part (s := t) (p := q)
      simpa [Path.meets] using ⟨x :: xs, by simp [Path.takes], h⟩
  | part s p ih =>
    cases q with
    | done => simp only [Path.meets, Bool.false_eq_true, false_iff]; rintro ⟨_ | ⟨x, xs⟩, h, h'⟩ <;> simp [Path.takes] at h h'
    | many =>
      obtain ⟨x, xs, h⟩ := Path.some_part (s := s) (p := p)
      simpa [Path.meets] using ⟨x :: xs, h, by simp [Path.takes]⟩
    | part t q =>
      simp only [Path.meets, Bool.and_eq_true, Seg.meets_iff, ih]
      constructor
      · rintro ⟨⟨x, h1, h2⟩, xs, h3, h4⟩; exact ⟨x :: xs, by simp [Path.takes, *]⟩
      · rintro ⟨_ | ⟨x, xs⟩, h, h'⟩
        · simp [Path.takes] at h
        · simp only [Path.takes, Bool.and_eq_true] at h h'; exact ⟨⟨x, h.1, h'.1⟩, xs, h.2, h'.2⟩

theorem Path.within_iff {p q : Path} : p.within q = true ↔ ∀ xs, p.takes xs = true → q.takes xs = true := by
  induction p generalizing q with
  | done =>
    cases q with
    | done => simp [Path.within]
    | many | part => simpa [Path.within] using ⟨[], by simp [Path.takes]⟩
  | many =>
    cases q with
    | done => simpa [Path.within] using ⟨["a"], by simp [Path.takes]⟩
    | many => simp [Path.within]
    | part t q =>
      simp only [Path.within, Bool.false_eq_true, false_iff, Classical.not_forall]
      by_cases h : q = .done
      · exact ⟨["a", "a"], by simp [Path.takes], by simp [Path.takes, h]⟩
      · exact ⟨["a"], by simp [Path.takes], by simp [Path.takes, Path.takes_nil, h]⟩
  | part s p ih =>
    obtain ⟨x, hx⟩ := s.some
    obtain ⟨ys, hy⟩ := p.some
    cases q with
    | done =>
      simp only [Path.within, Bool.false_eq_true, false_iff, Classical.not_forall]
      exact ⟨x :: ys, by simp [Path.takes, *], by simp [Path.takes]⟩
    | many =>
      simp only [Path.within, true_iff]
      intro xs h; cases xs <;> simp_all [Path.takes]
    | part t q =>
      simp only [Path.within, Bool.and_eq_true, Seg.within_iff, ih]
      constructor
      · rintro ⟨h1, h2⟩ (_ | ⟨x, xs⟩) h
        · simp [Path.takes] at h
        · simp only [Path.takes, Bool.and_eq_true] at h ⊢; exact ⟨h1 _ h.1, h2 _ h.2⟩
      · intro h
        refine ⟨fun z hz => ?_, fun zs hz => ?_⟩
        · have := h (z :: ys) (by simp [Path.takes, *]); simp only [Path.takes, Bool.and_eq_true] at this; exact this.1
        · have := h (x :: zs) (by simp [Path.takes, *]); simp only [Path.takes, Bool.and_eq_true] at this; exact this.2

theorem Path.takesEnd_iff {p : Path} {xs : List String} : p.takesEnd xs = true ↔ ∃ front back, xs = front ++ back ∧ p.takes back = true := by
  induction xs with
  | nil => simp [Path.takesEnd, and_assoc]
  | cons x xs ih =>
    simp only [Path.takesEnd, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨f, b, rfl, h⟩)
      · exact ⟨[], _, rfl, h⟩
      · exact ⟨x :: f, b, rfl, h⟩
    · rintro ⟨_ | ⟨y, f⟩, b, e, h⟩
      · exact .inl (by simpa [e] using h)
      · simp only [List.cons_append, List.cons.injEq] at e; exact .inr ⟨f, b, e.2, h⟩

theorem Path.endsIn_iff {p q : Path} : p.endsIn q = true ↔ ∃ xs, p.takes xs = true ∧ q.takesEnd xs = true := by
  have whole {xs : List String} (h : q.takes xs = true) : q.takesEnd xs = true := Path.takesEnd_iff.2 ⟨[], xs, rfl, h⟩
  induction p with
  | done =>
    simp only [Path.endsIn, Bool.or_false, Path.meets_iff]
    constructor
    · rintro ⟨xs, h, h'⟩; exact ⟨xs, h, whole h'⟩
    · rintro ⟨xs, h, h'⟩
      cases xs with
      | nil => exact ⟨[], h, by simpa [Path.takesEnd] using h'⟩
      | cons => simp [Path.takes] at h
  | many =>
    cases q with
    | done => simpa [Path.endsIn] using ⟨[""], by simp [Path.takes], by simp [Path.takesEnd, Path.takes]⟩
    | many => simpa [Path.endsIn, Path.meets] using ⟨[""], by simp [Path.takes], by simp [Path.takesEnd, Path.takes]⟩
    | part t q =>
      obtain ⟨x, xs, h⟩ := Path.some_part (s := t) (p := q)
      simpa [Path.endsIn, Path.meets] using ⟨x :: xs, by simp [Path.takes], whole h⟩
  | part s p ih =>
    simp only [Path.endsIn, Bool.or_eq_true, Path.meets_iff, ih]
    constructor
    · rintro (⟨xs, h, h'⟩ | ⟨xs, h, h'⟩)
      · exact ⟨xs, h, whole h'⟩
      · obtain ⟨x, hx⟩ := s.some
        exact ⟨x :: xs, by simp [Path.takes, *], by simp [Path.takesEnd, h']⟩
    · rintro ⟨_ | ⟨x, xs⟩, h, h'⟩
      · simp [Path.takes] at h
      · simp only [Path.takesEnd, Bool.or_eq_true] at h'
        rcases h' with h' | h'
        · exact .inl ⟨_, h, h'⟩
        · simp only [Path.takes, Bool.and_eq_true] at h; exact .inr ⟨xs, h.2, h'⟩

/-- **`loose` only changes the end:** what it takes is what the path takes with one `/` more or less at the end. -/
theorem Path.loose_takes {p : Path} {xs : List String} (h : p.loose.takes xs = true) :
    p.takes (xs ++ [""]) = true ∨ ∃ ys, xs = ys ++ [""] ∧ p.takes ys = true := by
  fun_induction Path.loose generalizing xs with
  | case1 =>
    match xs with
    | [] | _ :: _ :: _ => simp [Path.takes] at h
    | [x] => simp only [Path.takes, Seg.takes, Bool.and_eq_true, beq_iff_eq] at h; exact .inr ⟨[], by simp [← h.1], rfl⟩
  | case2 => cases xs with
    | nil => exact .inl (by simp [Path.takes, Seg.takes])
    | cons => simp [Path.takes] at h
  | case3 s p _ ih =>
    cases xs with
    | nil => simp [Path.takes] at h
    | cons x xs =>
      simp only [Path.takes, Bool.and_eq_true] at h
      rcases ih h.2 with h' | ⟨ys, rfl, h'⟩
      · exact .inl (by simp [Path.takes, h.1, h'])
      · exact .inr ⟨x :: ys, rfl, by simp [Path.takes, h.1, h']⟩
  | case4 => exact .inl (by simp [Path.takes])

/-- The parts of the paths of an operation. -/
def Op.parts (o : Op) (xs : List String) : Bool := if o.prefixed then o.path.takesEnd xs else o.path.takes xs

theorem Op.pathMeets_iff {c s : Op} : c.pathMeets s = true ↔ ∃ xs, c.parts xs = true ∧ s.parts xs = true := by
  have swap {P Q : List String → Prop} : (∃ xs, P xs ∧ Q xs) ↔ ∃ xs, Q xs ∧ P xs := by simp only [and_comm]
  unfold Op.pathMeets Op.parts
  cases c.prefixed <;> cases s.prefixed <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.or_eq_true, Path.meets_iff, Path.endsIn_iff]
  · exact swap
  · have more {p : Path} {f xs : List String} (h : p.takesEnd xs = true) : p.takesEnd (f ++ xs) = true := by
      obtain ⟨g, b, rfl, hb⟩ := Path.takesEnd_iff.1 h; exact Path.takesEnd_iff.2 ⟨f ++ g, b, by simp, hb⟩
    have whole {p : Path} {xs : List String} (h : p.takes xs = true) : p.takesEnd xs = true := Path.takesEnd_iff.2 ⟨[], xs, rfl, h⟩
    constructor
    · rintro (⟨xs, h, h'⟩ | ⟨xs, h, h'⟩)
      · exact ⟨xs, whole h, h'⟩
      · exact ⟨xs, h', whole h⟩
    · rintro ⟨xs, h, h'⟩
      -- Of two ends of one list one is an end of the other.
      obtain ⟨f, b, rfl, hb⟩ := Path.takesEnd_iff.1 h
      obtain ⟨g, d, e, hd⟩ := Path.takesEnd_iff.1 h'
      rcases List.append_eq_append_iff.1 e with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
      · exact .inl ⟨_, hb, Path.takesEnd_iff.2 ⟨a, d, rfl, hd⟩⟩
      · exact .inr ⟨_, hd, Path.takesEnd_iff.2 ⟨a, b, rfl, hb⟩⟩

theorem Op.parts_some (o : Op) : ∃ xs, o.parts xs = true := by
  obtain ⟨xs, h⟩ := o.path.some
  refine ⟨xs, ?_⟩
  unfold Op.parts; split
  · exact Path.takesEnd_iff.2 ⟨[], _, rfl, h⟩
  · exact h

theorem Op.takes_eq {o : Op} {r : Request} : o.takes r = (o.method.all (· == r.method) && o.parts r.parts) := by unfold Op.takes Op.parts; rfl

/-- **"No" is said exactly if the server takes no request that the client can send.** So a route is never left out while one request of this form can come to it. -/
theorem meets_no {c s : Op} : c.meets s = .no ↔ ∀ r, c.takes r = true → s.mayTake r = false := by
  have within : c.within s = true → ∀ r, c.takes r = true → s.takes r = true := by
    intro h r hr
    simp only [Op.within, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
    simp only [Op.takes_eq, Op.parts, h.1.1.1, h.1.1.2, Bool.and_eq_true] at hr ⊢
    refine ⟨?_, Path.within_iff.1 h.2 _ hr.2⟩
    rcases h.1.2 with h | h
    · simp [h]
    · exact h ▸ hr.1
  have one (s : Op) : (c.methodMeets s && c.pathMeets s) = true ↔ ∃ r, c.takes r = true ∧ (s.takes r = true ∨ r.method = "HEAD" ∧ s.takes { r with method := "GET" } = true) := by
    simp only [Bool.and_eq_true, Op.pathMeets_iff, Op.methodMeets, Op.takes_eq]
    constructor
    · rintro ⟨hm, xs, h1, h2⟩
      cases hc : c.method with
      | none =>
        cases hs : s.method with
        | none => exact ⟨⟨"GET", xs⟩, by simp [h1], .inl (by simp [h2])⟩
        | some n => exact ⟨⟨n, xs⟩, by simp [h1], .inl (by simp [h2])⟩
      | some m =>
        refine ⟨⟨m, xs⟩, by simp [h1], ?_⟩
        cases hs : s.method with
        | none => exact .inl (by simp [h2])
        | some n =>
          simp only [hc, hs, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hm
          rcases hm with rfl | ⟨rfl, rfl⟩
          · exact .inl (by simp [h2])
          · exact .inr (by simp [h2])
    · rintro ⟨r, ⟨h1, h2⟩, h⟩
      refine ⟨?_, r.parts, h2, h.elim (·.2) (·.2.2)⟩
      cases hc : c.method <;> cases hs : s.method <;> simp_all
      grind
  have both : (c.methodMeets s && (c.pathMeets s || c.pathMeets s.loose)) = true ↔ ∃ r, c.takes r = true ∧ s.mayTake r = true := by
    have same : c.methodMeets s.loose = c.methodMeets s := rfl
    have h1 := one s
    have h2 := one s.loose
    rw [same] at h2
    rw [Bool.and_or_distrib_left, Bool.or_eq_true, h1, h2]
    simp only [Op.mayTake, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro (⟨r, h, h' | h'⟩ | ⟨r, h, h' | h'⟩)
      · exact ⟨r, h, .inl (.inl h')⟩
      · exact ⟨r, h, .inr ⟨h'.1, .inl h'.2⟩⟩
      · exact ⟨r, h, .inl (.inr h')⟩
      · exact ⟨r, h, .inr ⟨h'.1, .inr h'.2⟩⟩
    · rintro ⟨r, h, (h' | h') | ⟨h0, h' | h'⟩⟩
      · exact .inl ⟨r, h, .inl h'⟩
      · exact .inr ⟨r, h, .inl h'⟩
      · exact .inl ⟨r, h, .inr ⟨h0, h'⟩⟩
      · exact .inr ⟨r, h, .inr ⟨h0, h'⟩⟩
  unfold Op.meets
  split
  · next h =>
    simp only [reduceCtorEq, false_iff, Classical.not_forall]
    obtain ⟨xs, hx⟩ := c.parts_some
    refine ⟨⟨c.method.getD "GET", xs⟩, ?_⟩
    have hr : c.takes ⟨c.method.getD "GET", xs⟩ = true := by rw [Op.takes_eq]; cases c.method <;> simp [hx]
    exact ⟨hr, by simp [Op.mayTake, within h _ hr]⟩
  · split
    · next h => obtain ⟨r, h1, h2⟩ := both.1 h; simp only [reduceCtorEq, false_iff, Classical.not_forall]; exact ⟨r, h1, by simp [h2]⟩
    · next h =>
      simp only [true_iff]
      intro r hr
      exact Bool.eq_false_iff.2 fun hs => h (both.2 ⟨r, hr, hs⟩)

/-- **"Surely" means that the route takes each request that the client can send.** -/
theorem meets_surely {c s : Op} (h : c.meets s = .surely) : ∀ r, c.takes r = true → s.takes r = true := by
  intro r hr
  have h : c.within s = true := by unfold Op.meets at h; split at h; · assumption
                                   split at h <;> cases h
  simp only [Op.within, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
  simp only [Op.takes_eq, Op.parts, h.1.1.1, h.1.1.2, Bool.and_eq_true] at hr ⊢
  refine ⟨?_, Path.within_iff.1 h.2 _ hr.2⟩
  rcases h.1.2 with h | h
  · simp [h]
  · exact h ▸ hr.1

/-- **And it is said whenever that is so,** if neither has a `{prefix}`. So with `meets_no`, "can be" is only said if some requests come there and some do not. With a `{prefix}` it
is never "surely", since the two can have another one. -/
theorem surely_of {c s : Op} (hc : c.prefixed = false) (hs : s.prefixed = false) (h : ∀ r, c.takes r = true → s.takes r = true) : c.meets s = .surely := by
  have h : c.within s = true := by
    simp only [Op.takes_eq, Op.parts, hc, hs, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
    simp only [Op.within, hc, hs, Bool.not_false, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.true_and]
    obtain ⟨xs, hx⟩ := c.path.some
    constructor
    · cases hm : s.method with
      | none => exact .inl rfl
      | some n =>
        refine .inr ?_
        cases hd : c.method with
        | none => have := (h ⟨n ++ "x", xs⟩ ⟨by simp [hd], hx⟩).1
                  simp only [hm, Option.all_some, beq_iff_eq] at this
                  exact absurd (congrArg String.length this) (by simp [String.length_append])
        | some m => have := (h ⟨m, xs⟩ ⟨by simp [hd], hx⟩).1
                    simp only [hm, Option.all_some, beq_iff_eq] at this
                    exact congrArg some this.symm
    · refine Path.within_iff.2 fun ys hy => (h ⟨c.method.getD "GET", ys⟩ ⟨?_, hy⟩).2
      cases c.method <;> simp
  simp [Op.meets, h]

/-- **A route that is called clear takes each request of the client, and each other route that can take one takes all that this one takes.** So no other route is more specific.
That the server gives a request to the most specific one is not said: Go's does, and one that takes the first can choose a wider one. -/
theorem clear_narrowest {c s : Op} {others : List Op} (h : c.clear s others = true) :
    (∀ r, c.takes r = true → s.takes r = true) ∧ ∀ o ∈ others, ∀ r, c.takes r = true → o.mayTake r = true → ∀ r', s.takes r' = true → o.takes r' = true := by
  simp only [Op.clear, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at h
  refine ⟨meets_surely h.1, fun o ho r hr hm r' hr' => ?_⟩
  rcases h.2 o ho with (rfl | hn) | hw
  · exact hr'
  · simp [meets_no.1 hn r hr] at hm
  · exact meets_surely (by simp [Op.meets, hw]) r' hr'

theorem Path.same_within {p q : Path} (h : p.same q = true) : p.within q = true := by
  fun_induction Path.same p q <;> simp_all [Path.within]

/-- **The same path is a request that both have.** Each request of the client with nothing in front of its path is one of the route. A `{prefix}` can be more than nothing, and then the
request can go elsewhere: that is why this is no "surely". -/
theorem same_takes {c s : Op} (h : c.same s = true) :
    (∀ r, ({ c with prefixed := false } : Op).takes r = true → c.takes r = true ∧ s.takes r = true) ∧ ∃ r, c.takes r = true ∧ s.takes r = true := by
  simp only [Op.same, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨hp, hm⟩, hs⟩ := h
  have all : ∀ r, ({ c with prefixed := false } : Op).takes r = true → c.takes r = true ∧ s.takes r = true := by
    intro r hr
    simp only [Op.takes_eq, Op.parts, hp, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hr ⊢
    refine ⟨⟨hr.1, ?_⟩, ?_, Path.within_iff.1 (Path.same_within hs) _ hr.2⟩
    · split
      · exact Path.takesEnd_iff.2 ⟨[], _, rfl, hr.2⟩
      · exact hr.2
    · rcases hm with hm | hm
      · simp [hm]
      · exact hm ▸ hr.1
  obtain ⟨xs, hx⟩ := c.path.some
  exact ⟨all, ⟨c.method.getD "GET", xs⟩, all _ (by simp only [Op.takes_eq, Op.parts, Bool.false_eq_true, ite_false, hx, Bool.and_true]; cases c.method <;> simp)⟩

/-- **So the route of a chain is no guess between two.** Each other route with the same path takes all that this one takes. -/
theorem likely_narrowest {c s : Op} {others : List Op} (h : c.likely s others = true) :
    c.same s = true ∧ ∀ o ∈ others, c.same o = true → ∀ r, s.takes r = true → o.takes r = true := by
  simp only [Op.likely, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  refine ⟨h.1, fun o ho hs r hr => ?_⟩
  rcases h.2 o ho with (rfl | hn) | hw
  · exact hr
  · simp [hn] at hs
  · exact meets_surely (by simp [Op.meets, hw]) r hr

/-- info: 'Cli.Route.same_takes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms same_takes
/-- info: 'Cli.Route.likely_narrowest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms likely_narrowest
/-- info: 'Cli.Route.meets_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meets_no
/-- info: 'Cli.Route.meets_surely' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meets_surely
/-- info: 'Cli.Route.surely_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms surely_of
/-- info: 'Cli.Route.clear_narrowest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clear_narrowest

end Cli.Route
