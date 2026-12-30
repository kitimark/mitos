module

public import Mitos.Reach

@[expose] public section

/-!
# A walk that stays in one program until a link leaves it

Two programs never call each other, also if both use one list in a shared package. So links of some relations lead only to what is in the program that
the walk is in. A call of gRPC leaves it, and then nothing is known of the program.

The walk needs no new kind of state. Each point is there twice: `tag p` is `p` in the program of the start, and `p` is that thing in any program.
-/

namespace Mitos

/-- What a run of the code does. Program `i` has the names `has i`, and an operation that it calls or serves is one of them. A link of one of `rels` stays in the
program, and any other one can lead to each program that has its end. -/
inductive Runs {ι : Type} (q : Query) (W : World) (rels : List String) (has : ι → Name → Prop) (starts : List State) : ι → State → Prop where
  | here {i s} : s ∈ starts → has i s.name → Runs q W rels has starts i s
  | stay {i s t l} : Runs q W rels has starts i s → W l → Takes q s t l → l.rel ∈ rels → has i t.name → Runs q W rels has starts i t
  | leave {i j s t l} : Runs q W rels has starts i s → W l → Takes q s t l → l.rel ∉ rels → has j t.name → Runs q W rels has starts j t

/-- `cut` are the names that the program of the start does not have. -/
structure Scope where
  rels : List String
  cut : Name → Bool

/-- A wire as it is before the walk left its program. -/
def Scope.near (c : Scope) (tag : String → String) (w : Wire) : Wire :=
  { w with source := tag w.source, target := if c.rels.contains w.rel then tag w.target else w.target }

/-- The question `q` from the points `tag p`. -/
def Query.inside (q : Query) (tag : String → String) (c : Scope) : Query :=
  let own := q.wires.map (tag ·.target)
  { wires := q.wires ++ q.wires.map (c.near tag), skip := fun s => q.skip s || own.contains s.point && c.cut s.name }

def State.tagged (tag : String → String) (s : State) : State := { s with point := tag s.point }

variable {ι : Type} {q : Query} {W : World} {has : ι → Name → Prop} {starts : List State} {tag : String → String} {c : Scope}

/-- A plain point is never one of the others. -/
def Query.Plain (q : Query) (tag : String → String) : Prop := ∀ w ∈ q.wires, ∀ x ∈ q.wires, tag w.target ≠ x.target

theorem Takes.plain (hp : q.Plain tag) {s t : State} {l : Link} (h : Takes q s t l) : Takes (q.inside tag c) s t l := by
  obtain ⟨hk, w, hw, hs, hr, hn, rfl⟩ := h
  refine ⟨?_, w, List.mem_append_left _ hw, hs, hr, hn, rfl⟩
  have : (q.wires.map (tag ·.target)).contains w.target = false := by simpa using fun x hx => hp x hx w hw
  simp only [Query.inside, hk, this, Bool.false_or, Bool.false_and]

theorem Runs.begun {i : ι} {rels : List String} {t : State} (h : Runs q W rels has starts i t) : ∃ i, ∃ s ∈ starts, has i s.name := by
  induction h with
  | here hs hi => exact ⟨_, _, hs, hi⟩
  | stay _ _ _ _ _ ih => exact ih
  | leave _ _ _ _ _ ih => exact ih

/-- A run begins at one of its starts. -/
theorem Runs.from_one {i : ι} {rels : List String} {t : State} (h : Runs q W rels has starts i t) : ∃ s ∈ starts, Runs q W rels has [s] i t := by
  induction h with
  | here hs hi => exact ⟨_, hs, .here List.mem_cons_self hi⟩
  | stay _ hl ht hr hi ih => obtain ⟨s, hs, ih⟩ := ih; exact ⟨s, hs, ih.stay hl ht hr hi⟩
  | leave _ hl ht hr hi ih => obtain ⟨s, hs, ih⟩ := ih; exact ⟨s, hs, ih.leave hl ht hr hi⟩

/-- And with more starts there are no fewer runs. -/
theorem Runs.mono {more : List State} (hs : ∀ s ∈ starts, s ∈ more) {i : ι} {rels : List String} {t : State} (h : Runs q W rels has starts i t) :
    Runs q W rels has more i t := by
  induction h with
  | here h hi => exact .here (hs _ h) hi
  | stay _ hl ht hr hi ih => exact ih.stay hl ht hr hi
  | leave _ hl ht hr hi ih => exact ih.leave hl ht hr hi

/-- **Nothing that runs is lost.** If no program with the start has a name of `cut`, then what a run comes to, the walk comes to, at one of the two points. -/
theorem Runs.reach {i : ι} {t : State} (hp : q.Plain tag) (hk : ∀ t, q.skip t = false → q.skip (t.tagged tag) = false)
    (hc : ∀ i, (∃ s ∈ starts, has i s.name) → ∀ n, has i n → c.cut n = false) (h : Runs q W c.rels has starts i t) :
    Reach (q.inside tag c) W (starts.map (·.tagged tag)) t ∨
      (∃ s ∈ starts, has i s.name) ∧ Reach (q.inside tag c) W (starts.map (·.tagged tag)) (t.tagged tag) := by
  induction h with
  | here hs hi => exact .inr ⟨⟨_, hs, hi⟩, .here (List.mem_map.2 ⟨_, hs, rfl⟩)⟩
  | @stay i s t l _ hl ht hr hi ih =>
    rcases ih with ih | ⟨hs, ih⟩
    · exact .inl (ih.hop hl (ht.plain hp))
    · refine .inr ⟨hs, ih.hop hl ?_⟩
      obtain ⟨hq, w, hw, h1, h2, h3, rfl⟩ := ht
      have hn : c.cut (l.far w.given) = false := hc i hs _ hi
      have hq : (q.inside tag c).skip (State.tagged tag ⟨w.target, l.far w.given⟩) = false := by
        simp only [Query.inside, State.tagged, hn, Bool.and_false, Bool.or_false]; exact hk _ hq
      refine ⟨hq, c.near tag w, List.mem_append_right _ (List.mem_map.2 ⟨w, hw, rfl⟩), by simp [Scope.near, State.tagged, h1],
        h2, h3, ?_⟩
      simp [Scope.near, State.tagged, ← h2, hr, Wire.given]
  | @leave i j s t l _ hl ht hr _ ih =>
    rcases ih with ih | ⟨hs, ih⟩
    · exact .inl (ih.hop hl (ht.plain hp))
    · refine .inl (ih.hop hl ?_)
      have hq := (ht.plain (c := c) hp).1
      obtain ⟨-, w, hw, h1, h2, h3, rfl⟩ := ht
      refine ⟨hq, c.near tag w, List.mem_append_right _ (List.mem_map.2 ⟨w, hw, rfl⟩), by simp [Scope.near, State.tagged, h1], h2, h3, ?_⟩
      simp [Scope.near, ← h2, hr, Wire.given]

/-- **Each way that is found is one of the plain question.** `un` takes the mark away again. -/
theorem Takes.untag {un : String → String}
    (hu : ∀ w ∈ q.wires, un (tag w.source) = w.source ∧ un (tag w.target) = w.target ∧ un w.source = w.source ∧ un w.target = w.target)
    (hk : ∀ s, q.skip s = false → q.skip (s.tagged un) = false) {s t : State} {l : Link}
    (h : Takes (q.inside tag c) s t l) : Takes q (s.tagged un) (t.tagged un) l := by
  obtain ⟨hq, w, hw, h1, h2, h3, rfl⟩ := h
  simp only [Query.inside, Bool.or_eq_false_iff] at hq
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨-, -, a, b⟩ := hu w hw
    exact ⟨hk _ hq.1, w, hw, by simp [State.tagged, ← h1, a], h2, h3, by simp [State.tagged, b]⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    obtain ⟨a, b, -, d⟩ := hu x hx
    refine ⟨hk _ hq.1, x, hx, by simp [State.tagged, ← h1, Scope.near, a], h2, h3, ?_⟩
    simp only [State.tagged, Scope.near, Wire.given, State.mk.injEq]
    exact ⟨by split <;> simp [b, d], rfl⟩

/-- If every program has every name, a run is a walk. -/
theorem Reach.runs (i : ι) (ha : ∀ i n, has i n) {rels : List String} {t : State} (h : Reach q W starts t) : Runs q W rels has starts i t := by
  obtain ⟨n, h⟩ := h
  induction h generalizing i with
  | here hs => exact .here hs (ha _ _)
  | @hop _ _ _ l _ hl ht ih =>
    by_cases hr : l.rel ∈ rels
    · exact .stay (ih i) hl ht hr (ha _ _)
    · exact .leave (ih i) hl ht hr (ha _ _)

/-- Each run is a walk, so a walk that comes nowhere is enough for a "no". -/
theorem Runs.plain {i : ι} {rels : List String} {t : State} (h : Runs q W rels has starts i t) : Reach q W starts t := by
  induction h with
  | here hs _ => exact .here hs
  | stay _ hl ht _ _ ih => exact ih.hop hl ht
  | leave _ hl ht _ _ ih => exact ih.hop hl ht

theorem Runs.has_name {i : ι} {rels : List String} {t : State} (h : Runs q W rels has starts i t) : has i t.name := by
  cases h <;> assumption

/-- **Backward is the same question.** What runs from a start to `t` is what the flipped question finds from `t`, in the same programs. -/
theorem Runs.back {i : ι} {rels : List String} {t : State} (hq : ∀ s, q.skip s = false) (h : Runs q W rels has starts i t) :
    ∃ a ∈ starts, ∃ j, Runs q.flip W rels has [t] j a := by
  suffices ∀ t0, Runs q.flip W rels has [t0] i t → ∃ a ∈ starts, ∃ j, Runs q.flip W rels has [t0] j a from this t (.here List.mem_cons_self h.has_name)
  intro t0 h0
  induction h with
  | here hs _ => exact ⟨_, hs, _, h0⟩
  | stay h hl ht hr _ ih => exact ih (h0.stay hl (ht.flip (hq _)) hr h.has_name)
  | leave h hl ht hr _ ih => exact ih (h0.leave hl (ht.flip (hq _)) hr h.has_name)

/-- info: 'Mitos.Runs.back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Runs.back
/-- info: 'Mitos.Runs.reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Runs.reach

end Mitos
