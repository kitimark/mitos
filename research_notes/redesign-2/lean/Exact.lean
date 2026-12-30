module
public import Flow
meta import Flow
@[expose] public section
/-! The solution of the flow is exact: nothing is missing (`calls_known`) and nothing is there without a reason. The reason is also what an answer
prints for "found by which rule". -/
namespace Flow
set_option autoImplicit false

/-- Why place `p` can have function `f`: the premises that a reason names. -/
inductive Why where
  | put
  | copy (src : Nat)
  /-- By call `c`, if `g` runs there, out of place `src`. -/
  | bind (c g src : Nat)
  /-- `f` is a function that nobody knows, and call `c` of it gives back such a one. -/
  | strange (c : Nat)
  deriving Repr, DecidableEq

/-- What the facts give, and nothing else. -/
inductive Derived (F : Facts) : Nat → Nat → Prop where
  | put {p f : Nat} : (p, f) ∈ F.holds → Derived F p f
  | copy {d s f : Nat} : (d, s) ∈ F.copies → Derived F s f → Derived F d f
  | bind {c : Nat} {k : Call} {g d s f : Nat} : F.calls[c]? = some k → Derived F k.fn g → (d, s) ∈ binds k F.fns[g]! → Derived F s f → Derived F d f
  | strange {c : Nat} {k : Call} {f d : Nat} : F.calls[c]? = some k → Derived F k.fn f → F.fns[f]!.unknown = true → some d ∈ k.results → Derived F d f

/-- For each entry of the solution a reason and how deep it is. The solver writes it down, and nobody trusts it. -/
abbrev Reasons := Nat → Nat → Option (Nat × Why)

def under (S : Sol) (R : Reasons) (n p f : Nat) : Bool := S.has p f && (R p f).any (·.1 < n)

def reasonOk (F : Facts) (S : Sol) (R : Reasons) (p f : Nat) : Bool := match R p f with
  | none => false
  | some (_, .put) => F.holds.contains (p, f)
  | some (n, .copy s) => F.copies.contains (p, s) && under S R n s f
  | some (n, .bind c g s) => (F.calls[c]?).any fun k => under S R n k.fn g && (binds k F.fns[g]!).contains (p, s) && under S R n s f
  | some (n, .strange c) => (F.calls[c]?).any fun k => under S R n k.fn f && F.fns[f]!.unknown && k.results.contains (some p)

/-- Each entry has a reason, and each premise is an entry with a smaller depth. -/
def grounded (F : Facts) (S : Sol) (R : Reasons) : Bool :=
  (List.range S.sets.size).all fun p => (S.at p).all fun f => reasonOk F S R p f

theorem grounded_iff {F : Facts} {S : Sol} {R : Reasons} (hg : grounded F S R = true) {p f : Nat} (h : f ∈ S.at p) : reasonOk F S R p f = true := by
  simp only [grounded, List.all_eq_true, List.mem_range] at hg
  refine hg p (Classical.byContradiction fun hn => ?_) f h
  simp [Sol.at, Array.getElem?_eq_none (Nat.le_of_not_lt hn)] at h

theorem derived_of {F : Facts} {S : Sol} {R : Reasons} (hg : grounded F S R = true) :
    ∀ (n p f : Nat) (w : Why), f ∈ S.at p → R p f = some (n, w) → Derived F p f := by
  intro n
  induction n using Nat.strongRecOn with | _ n ih =>
  intro p f w hf h
  have low {q g : Nat} (hu : under S R n q g = true) : Derived F q g := by
    simp only [under, Bool.and_eq_true] at hu
    obtain ⟨⟨m, v⟩, hm, hl⟩ := (Option.any_eq_true _ _).1 hu.2
    exact ih m (by simpa using hl) q g v (Sol.has_iff.1 hu.1) hm
  have hk := grounded_iff hg hf
  unfold reasonOk at hk
  rw [h] at hk
  cases w with
  | put => exact .put (by simpa using hk)
  | copy s => simp only [Bool.and_eq_true, List.contains_iff_mem] at hk; exact .copy hk.1 (low hk.2)
  | bind c g s =>
    obtain ⟨k, e, hk⟩ := (Option.any_eq_true _ _).1 hk
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hk
    exact .bind e (low hk.1.1) hk.1.2 (low hk.2)
  | strange c =>
    obtain ⟨k, e, hk⟩ := (Option.any_eq_true _ _).1 hk
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hk
    exact .strange e (low hk.1.1) hk.1.2 hk.2

theorem derived_iff_of {F : Facts} {S : Sol} {R : Reasons} (hg : grounded F S R = true) {p f : Nat} (h : f ∈ S.at p) : Derived F p f := by
  have := grounded_iff hg h
  unfold reasonOk at this
  cases e : R p f with
  | none => simp [e] at this
  | some x => exact derived_of hg x.1 p f x.2 h e

theorem has_of_derived {F : Facts} {S : Sol} (hc : check F S = true) {p f : Nat} (h : Derived F p f) : f ∈ S.at p := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, Array.all_eq_true] at hc
  obtain ⟨⟨hh, hp⟩, hk⟩ := hc
  induction h with
  | put h => exact Sol.has_iff.1 (hh _ h)
  | copy h _ ih => exact Sol.sub_mem (hp _ h) ih
  | bind e _ hb _ ih1 ih2 =>
    obtain ⟨hl, rfl⟩ := Array.getElem?_eq_some_iff.1 e
    exact Sol.sub_mem ((hk _ hl _ ih1).1 _ hb) ih2
  | strange e _ hu hr ih =>
    obtain ⟨hl, rfl⟩ := Array.getElem?_eq_some_iff.1 e
    have := (hk _ hl _ ih).2
    simp only [hu, Bool.not_true, Bool.false_or, List.all_eq_true] at this
    exact Sol.has_iff.1 (this _ hr)

/-- What can be put somewhere by the facts, some run of them does put there, from any state on. -/
theorem runs_of_derived {F : Facts} {p f : Nat} (h : Derived F p f) : ∀ s : State Nat, Runs F id s →
    ∃ t, Runs F id t ∧ t.val p = some f ∧ ∀ x ∈ s.made, x ∈ t.made := by
  induction h with
  | @put p f h => intro s r; exact ⟨_, r.step (.put p f h), by simp [State.set], fun _ h => h⟩
  | @copy d q f h _ ih =>
    intro s r
    obtain ⟨t, r, hv, hm⟩ := ih s r
    exact ⟨_, r.step (.copy d q h), by simp [State.set, hv], hm⟩
  | @bind c k g d q f e _ hb _ ih1 ih2 =>
    intro s r
    obtain ⟨t, r, hv, hm⟩ := ih1 s r
    obtain ⟨u, r, hv, hm'⟩ := ih2 _ (r.step (.call c k k.fn g e rfl hv))
    exact ⟨_, r.step (.bind c k g d q (hm' _ List.mem_cons_self) e hb), by simp [State.set, hv], fun x h => hm' _ (List.mem_cons_of_mem _ (hm x h))⟩
  | @strange c k f d e _ hu hr ih =>
    intro s r
    obtain ⟨t, r, hv, hm⟩ := ih s r
    exact ⟨_, (r.step (.call c k k.fn f e rfl hv)).step (.strange c k f d List.mem_cons_self e hu hr), by simp [State.set],
      fun x h => List.mem_cons_of_mem _ (hm x h)⟩

/-- **Exact.** After both checks, a call can run `f` in the solution if and only if some run of the facts makes that call. -/
theorem solution_exact {F : Facts} {S : Sol} {R : Reasons} (hc : check F S = true) (hg : grounded F S R = true)
    {c : Nat} {k : Call} (hk : F.calls[c]? = some k) {f : Nat} :
    f ∈ S.at k.fn ↔ ∃ s : State Nat, Runs F id s ∧ (c, f) ∈ s.made := by
  constructor
  · intro h
    obtain ⟨t, r, hv, -⟩ := runs_of_derived (derived_iff_of hg h) {} .start
    exact ⟨_, r.step (.call c k k.fn f hk rfl hv), List.mem_cons_self⟩
  · rintro ⟨s, r, h⟩; exact calls_known hc r h hk

/-! ### "What has to have the same signature" (#1958) -/

/-- One place can have both, or both are the same method of two types that fit one interface. `fit` is that list, from the proved `canBe`,
also for an interface that nobody calls. -/
inductive Together (F : Facts) (fit : List (Nat × Nat)) : Nat → Nat → Prop where
  | place {p f g : Nat} : Derived F p f → Derived F p g → Together F fit f g
  | shape {m f g : Nat} : (m, f) ∈ fit → (m, g) ∈ fit → Together F fit f g

def together (S : Sol) (fit : List (Nat × Nat)) (f : Nat) : List Nat :=
  ((S.sets.toList.filter (·.contains f)).flatten ++ ((fit.filter (·.2 == f)).flatMap fun (m, _) => (fit.filter (·.1 == m)).map (·.2)))

theorem together_iff {F : Facts} {S : Sol} {R : Reasons} {fit : List (Nat × Nat)} (hc : check F S = true) (hg : grounded F S R = true) {f g : Nat} :
    g ∈ together S fit f ↔ Together F fit f g := by
  have d {p f : Nat} : f ∈ S.at p ↔ Derived F p f := ⟨derived_iff_of hg, has_of_derived hc⟩
  have at_ (xs : List Nat) : (∃ p, S.at p = xs ∧ xs ≠ []) ↔ xs ∈ S.sets.toList ∧ xs ≠ [] := by
    constructor
    · rintro ⟨p, rfl, hn⟩
      refine ⟨?_, hn⟩
      unfold Sol.at at hn ⊢
      cases h : S.sets[p]? with
      | none => simp [h] at hn
      | some x => simpa using Array.mem_of_getElem? h
    · rintro ⟨h, hn⟩
      obtain ⟨p, hp, rfl⟩ := Array.mem_iff_getElem.1 (Array.mem_def.2 h)
      exact ⟨p, by simp [Sol.at, hp], hn⟩
  simp only [together, List.mem_append, List.mem_flatten, List.mem_filter, List.contains_iff_mem, List.mem_flatMap, List.mem_map, beq_iff_eq]
  constructor
  · rintro (⟨xs, ⟨hx, hf⟩, hg⟩ | ⟨⟨m, f'⟩, ⟨h1, rfl⟩, ⟨m', g'⟩, ⟨h2, rfl⟩, rfl⟩)
    · obtain ⟨p, rfl, -⟩ := (at_ xs).2 ⟨hx, List.ne_nil_of_mem hf⟩
      exact .place (d.1 hf) (d.1 hg)
    · exact .shape h1 h2
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact .inl ⟨_, ⟨((at_ _).1 ⟨_, rfl, List.ne_nil_of_mem (d.2 h1)⟩).1, d.2 h1⟩, d.2 h2⟩
    · exact .inr ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, rfl⟩

/-! `func pick(k int) func(int) int { if k == 0 { return a }; return b }`, form 1 of #1958: place 0 is the result of `pick`. -/
private def F58 : Facts := { holds := [(0, 1), (0, 2)], copies := [], fns := #[{}, {}, {}], calls := #[{ fn := 0 }] }
private def S58 : Sol := { sets := #[[1, 2]] }
#guard check F58 S58 && grounded F58 S58 fun p f => if p == 0 && (f == 1 || f == 2) then some (0, .put) else none
#guard (together S58 [] 1).contains 2
-- An entry without a reason is refused, and one that is missing too.
#guard !grounded F58 { sets := #[[1, 2, 0]] } fun p f => if p == 0 && (f == 1 || f == 2) then some (0, .put) else none
#guard !check F58 { sets := #[[1]] }

#print axioms solution_exact
#print axioms together_iff
end Flow
