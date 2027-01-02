module

public import Mitos.Leads
public import Mitos.Direct

@[expose] public section

/-!
# The two doubts of an answer: what can be missing, and what can be wrong

**Missing.** What an answer lacks lies behind a hole that it names (`behind`). A hole is of one of two kinds. It `opens` an answer: something at this place is
not known, and a look at it settles that. Or a written sentence says that nothing is missing there, and the answer has that sentence: "none, unless …".
Which kind a hole is does not come from here.

**Wrong.** Some links are written in the code, and others only fit. `strong` has the links of an answer that are good enough, and the same search over these
says which names need no other one (`strong_iff`).

All of it is about the facts that the readers gave. That a reader tells the truth is no part of it.
-/

namespace Mitos
open Std

/-! ### The line "missing" -/

inductive Missing where
  /-- The walk met no hole. -/
  | none
  /-- Nothing is missing if the sentences of these holes are true. -/
  | unless (sentences : List Hole)
  /-- A link can be missing at each of `opens`. -/
  | canBe (opens rest : List Hole)

def Missing.of (opens : Hole → Bool) (hs : List Hole) : Missing :=
  match hs.filter opens, hs.filter (!opens ·) with
  | [], [] => .none
  | [], g :: gs => .unless (g :: gs)
  | o :: os, gs => .canBe (o :: os) gs

theorem Missing.of_none {opens : Hole → Bool} {hs : List Hole} : Missing.of opens hs = .none ↔ hs = [] := by
  constructor
  · intro h
    unfold of at h
    split at h <;> try cases h
    next h1 h2 =>
      refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
      have h1 := List.filter_eq_nil_iff.1 h1 x hx
      have h2 := List.filter_eq_nil_iff.1 h2 x hx
      simp_all
  · rintro rfl; rfl

/-- Then each hole is one of those that are shown, and none of them opens. -/
theorem Missing.of_unless {opens : Hole → Bool} {hs gs : List Hole} (h : Missing.of opens hs = .unless gs) : ∀ x ∈ hs, x ∈ gs ∧ opens x = false := by
  unfold of at h
  split at h <;> try cases h
  next h1 h2 =>
    intro x hx
    have ho : opens x = false := by simpa using List.filter_eq_nil_iff.1 h1 x hx
    exact ⟨h2 ▸ List.mem_filter.2 ⟨hx, by simp [ho]⟩, ho⟩

/-- **A link is never dropped in silence.** A part that leaves links out and has a hole over each of them still tells the truth. -/
theorem Part.True.drop {g : Groups} {p : Part} {W : World} (h : p.True g W) (keep : Link → Bool) (new : List Hole)
    (hn : ∀ l ∈ p.links, keep l = false → ∃ o ∈ new, o.covers g l = true) :
    ({ p with links := p.links.filter keep, holes := new ++ p.holes } : Part).True g W := by
  intro l hl hr
  rcases h l hl hr with hk | ⟨o, ho, hc⟩
  · cases hb : keep l
    · obtain ⟨o, ho, hc⟩ := hn l hk hb
      exact .inr ⟨o, List.mem_append_left _ ho, hc⟩
    · exact .inl (List.mem_filter.2 ⟨hk, hb⟩)
  · exact .inr ⟨o, List.mem_append_right _ ho, hc⟩

theorem Chain.mono {q : Query} {L L' : Ledger} (h : ∀ l ∈ L.links, l ∈ L'.links) {t : State} :
    ∀ {w : List (State × Link)} {s : State}, Chain q L s w t → Chain q L' s w t
  | [], _, hc => hc
  | (_, _) :: _, _, ⟨hl, ht, hc⟩ => ⟨h _ hl, ht, Chain.mono h hc⟩

namespace Answer
variable {G : Graph} {q : Query} {starts : List State} (a : Answer G q starts) {W : World}

/-- "Nothing is missing" needs only that the parts which the answer names tell the truth. -/
theorem missing_none {opens : Hole → Bool} (hm : Missing.of opens a.holes = .none) (W : String → World)
    (ht : ∀ p ∈ a.given, p.True G.ledger.inGroup (W p.unit)) {t : State} (h : t ∉ a.states) :
    ¬ Reach q (fun l => ∃ u ∈ G.ledger.units, W u l) starts t :=
  a.true_of_given (by simp [complete, Missing.of_none.1 hm]) W ht h

/-- **"None, unless …" needs the sentences that are printed, and no other.** The sentence of a hole is true if the hole hides no link.
A sentence about links that no source looks for belongs to no hole. It is no part of this and limits what `W` is. -/
theorem missing_unless {opens : Hole → Bool} {gs : List Hole} (hm : Missing.of opens a.holes = .unless gs) (W : String → World)
    (ht : ∀ p ∈ a.given, p.True G.ledger.inGroup (W p.unit))
    (hi : ∀ g ∈ gs, ∀ l, (∃ u ∈ G.ledger.units, W u l) → g.covers G.ledger.inGroup l = true → l ∈ G.ledger.links)
    {t : State} (h : t ∉ a.states) : ¬ Reach q (fun l => ∃ u ∈ G.ledger.units, W u l) starts t := by
  intro hr
  obtain ⟨_, _, l, _, hl, hn, _, o, ho, hc⟩ := a.behind (G.ledger.accounted _ W ht) hr h
  exact hn (hi o (Missing.of_unless hm o ho).1 l hl hc)

/-! ### The line "wrong" -/

/-- The hops of an answer whose links are good enough, as a ledger of its own. With `holes` it says too what this part of the walk can lack (`strong_behind`). -/
def strong (ok : Link → Bool) (holes : List Hole := []) : Graph :=
  .of { units := [], parts := [{ unit := "strong", links := (a.hops.map (·.2.1)).filter ok, holes }], inGroup := G.ledger.inGroup }

theorem mem_hops {s t : State} {l : Link} : (s, l, t) ∈ a.hops ↔ s ∈ a.states ∧ l ∈ G.ledger.links ∧ Takes q s t l := by
  simp only [hops, List.mem_flatMap, List.mem_map, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨s', d, hs, l', t', hn, rfl, rfl, rfl⟩
    refine ⟨?_, G.mem_next.1 hn⟩
    obtain ⟨⟨x, k⟩, hx, he⟩ := List.mem_map.1 ((List.mergeSort_perm _ _).mem_iff.1 hs)
    cases he
    exact a.mem_states.2 ⟨k, HashMap.mem_toList_iff_getElem?_eq_some.1 hx⟩
  · rintro ⟨hs, hl, ht⟩
    obtain ⟨k, hk⟩ := a.mem_states.1 hs
    exact ⟨s, k.depth, (List.mergeSort_perm _ _).mem_iff.2 (List.mem_map.2 ⟨(s, k), HashMap.mem_toList_iff_getElem?_eq_some.2 hk, rfl⟩), l, t, G.mem_next.2 ⟨hl, ht⟩, rfl, rfl, rfl⟩

theorem mem_strong {ok : Link → Bool} {hs : List Hole} {l : Link} : l ∈ (a.strong ok hs).ledger.links ↔ (∃ s t, (s, l, t) ∈ a.hops) ∧ ok l = true := by
  simp [strong, Graph.of, Ledger.links]

theorem mem_strong_links {ok : Link → Bool} {hs : List Hole} {l : Link} (h : l ∈ (a.strong ok hs).ledger.links) : l ∈ G.ledger.links :=
  let ⟨⟨_, _, hh⟩, _⟩ := a.mem_strong.1 h; (a.mem_hops.1 hh).2.1

/-- **The groups are exact.** A name is in the strong group if and only if a way of only strong links leads there. -/
theorem strong_iff {ok : Link → Bool} {hs : List Hole} (b : Answer (a.strong ok hs) q starts) {t : State} :
    t ∈ b.states ↔ Reach q (fun l => l ∈ G.ledger.links ∧ ok l = true) starts t := by
  rw [b.mem_states_iff]
  constructor
  · rintro ⟨n, r⟩
    exact ⟨n, r.mono fun l hl => let ⟨⟨_, _, hh⟩, ho⟩ := a.mem_strong.1 hl; ⟨(a.mem_hops.1 hh).2.1, ho⟩⟩
  · rintro ⟨n, r⟩
    refine ⟨n, ?_⟩
    induction r with
    | here hs => exact .here hs
    | hop r hl ht ih =>
      have hs := a.mem_states_iff.2 ⟨_, r.mono fun _ h => h.1⟩
      exact .hop ih (a.mem_strong.2 ⟨⟨_, _, a.mem_hops.2 ⟨hs, hl.1, ht⟩⟩, hl.2⟩) ht

/-- **What the strong group lacks lies behind a hole that it met itself.** If a true way of only strong links leads to `t` and the group lacks it, then a true link that nobody found
leaves the group under one of its own holes. So a group without one lacks nothing of this kind, whatever holes the rest of the walk met. -/
theorem strong_behind {ok : Link → Bool} (b : Answer (a.strong ok a.holes) q starts) (ha : Accounted G.ledger a.rels W) {t : State}
    (r : Reach q (fun l => W l ∧ ok l = true) starts t) (h : t ∉ b.states) :
    ∃ l, W l ∧ ok l = true ∧ l ∉ G.ledger.links ∧ ∃ o ∈ b.holes, o.covers G.ledger.inGroup l = true := by
  obtain ⟨n, r⟩ := r
  induction r with
  | here hs => exact absurd ((a.strong_iff b).2 ⟨0, .here hs⟩) h
  | @hop n s t l _ hl ht ih =>
    by_cases hs : s ∈ b.states
    · have hr := (a.strong_iff b).1 hs
      have hs' : s ∈ a.states := a.mem_states_iff.2 (hr.imp fun _ r => r.mono fun _ h => h.1)
      by_cases hm : l ∈ G.ledger.links
      · exact absurd ((a.strong_iff b).2 (hr.hop ⟨hm, hl.2⟩ ht)) h
      · obtain ⟨o, ho, hc⟩ := (a.link_or_hole ha hs' hl.1 ht).resolve_left hm
        have hb : Accounted (a.strong ok a.holes).ledger b.rels (· = l) := by
          rintro _ rfl -
          exact .inr ⟨o, by simp [strong, Graph.of, Ledger.holes, ho], hc⟩
        exact ⟨l, hl.1, hl.2, hm, (b.link_or_hole hb hs rfl ht).resolve_left fun h => hm (a.mem_strong_links h)⟩
    · exact ih hs

/-- The way that is shown for such a name has only good links, and each is one that a source gave. -/
theorem strong_way {ok : Link → Bool} (b : Answer (a.strong ok) q starts) {t : State} (h : t ∈ b.states) :
    ∃ s ∈ starts, Chain q { units := [], parts := [{ unit := "strong", links := G.ledger.links.filter ok }] } s (b.way t) t := by
  obtain ⟨s, hs, hc, -⟩ := b.way_shortest h
  refine ⟨s, hs, hc.mono fun l hl => ?_⟩
  obtain ⟨⟨_, _, hh⟩, ho⟩ := a.mem_strong.1 hl
  have := (a.mem_hops.1 hh).2.1
  simpa [Ledger.links, ho] using this

/-- info: 'Mitos.Answer.missing_unless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms missing_unless
/-- info: 'Mitos.Answer.strong_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms strong_iff
/-- info: 'Mitos.Answer.strong_behind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms strong_behind

end Answer

/-- **"No, unless …".** If only written sentences stand at one end, a "not known" is a "no" as long as these are true. `opens` says nothing here: whoever
prints this has to print each hole of that end. A sentence that belongs to no hole is no part of this and limits what `W` is. -/
theorem leads_unless {G : Graph} {q : Query} {A B : List State} {near far : Bool} {n f : List Hole} (hA : ∀ a ∈ A, q.skip a = false) (hB : ∀ b ∈ B, q.skip b = false)
    (h : leads G q A B near far = some (.unknown n f)) {W : World} (ha : Accounted G.ledger q.rels W)
    (hi : (∀ g ∈ n, ∀ l, W l → g.covers G.ledger.inGroup l = true → l ∈ G.ledger.links) ∨
      ∀ g ∈ f, ∀ l, W l → g.covers G.ledger.inGroup l = true → l ∈ G.ledger.links) :
    ∀ s ∈ A, ∀ t ∈ B, ¬ Reach q W [s] t := by
  intro s hs t ht hr
  simp only [leads, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, -, h⟩ := h
  split at h
  · simp at h
  · next hno =>
    have out : ∀ b ∈ B, b ∉ a.states := fun b hb => by simpa using List.find?_eq_none.1 hno b hb
    split at h
    · simp at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨b, -, h⟩ := h
      split at h
      · simp at h
      · simp only [Option.pure_def, Option.some.injEq, Leads.unknown.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rcases hi with hi | hi
        · obtain ⟨_, _, l, _, hl, hk, _, o, ho, hc⟩ := a.behind (ha.mono a.rels_sub) (.of_mem hs hr) (out t ht)
          exact hk (hi o ho l hl hc)
        · by_cases hm : s ∈ b.states
          · -- The far walk came to `s` over known links, so the near one came to a goal.
            obtain ⟨u, hu, h2⟩ := (Reach.back_iff (W := (· ∈ G.ledger.links)) hA hB).2 ⟨s, hs, b.mem_states_iff.1 hm⟩
            exact out u hu (a.mem_states_iff.2 h2)
          · obtain ⟨_, _, l, _, hl, hk, _, o, ho, hc⟩ := b.behind (ha.mono fun r hr => q.flip_rels ▸ b.rels_sub r hr) (.of_mem ht (hr.back (hA s hs))) hm
            exact hk (hi o ho l hl hc)

/-- info: 'Mitos.leads_unless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leads_unless
/-- info: 'Mitos.Part.True.drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Part.True.drop

end Mitos
