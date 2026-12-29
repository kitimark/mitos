module

public import Mitos.Answer
public import Mitos.Accounted
public import Mitos.Reach

@[expose] public section

/-!
# What an answer says is so

What it has is reached, by a shortest way. What a complete one lacks, the code lacks.
-/

namespace Mitos
open Std

namespace Answer
variable {G : Graph} {q : Query} {starts : List State} (a : Answer G q starts) {W : World}

private theorem parts : rooted starts a.marks = true ∧ grounded G q starts a.marks = true ∧ closed G q a.marks = true := by
  have := a.ok; simp only [Bool.and_eq_true] at this; exact ⟨this.1.1, this.1.2, this.2⟩

theorem mem_states {s : State} : s ∈ a.states ↔ ∃ k, a.marks[s]? = some k := by
  simp only [states, List.mem_map]
  constructor
  · rintro ⟨⟨t, k⟩, h, rfl⟩; exact ⟨k, HashMap.mem_toList_iff_getElem?_eq_some.1 h⟩
  · rintro ⟨k, h⟩; exact ⟨(s, k), HashMap.mem_toList_iff_getElem?_eq_some.2 h, rfl⟩

theorem followed {s t : State} {l : Link} (hs : s ∈ a.states) (h : Takes q s t l) : l.rel ∈ a.rels := by
  obtain ⟨-, w, hw, hp, hr, -⟩ := h
  exact List.mem_eraseDups.2 (List.mem_map.2 ⟨w, List.mem_filter.2 ⟨hw, List.any_eq_true.2 ⟨s, hs, by simp [hp]⟩⟩, hr.symm⟩)

theorem rels_sub : ∀ r ∈ a.rels, r ∈ q.rels := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hr)
  exact List.mem_eraseDups.2 (List.mem_map.2 ⟨w, (List.mem_filter.1 hw).1, rfl⟩)

/-- What the check says about one mark. -/
theorem mark {t : State} {k : Mark} (h : a.marks[t]? = some k) : (k.depth = 0 ∧ t ∈ starts) ∨
    ∃ s l, k.parent = some (s, l) ∧ l ∈ G.ledger.links ∧ Takes q s t l ∧ ∃ ks, a.marks[s]? = some ks ∧ ks.depth + 1 = k.depth := by
  have := List.all_eq_true.1 a.parts.2.1 _ (HashMap.mem_toList_iff_getElem?_eq_some.2 h)
  dsimp only at this
  split at this
  · simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at this; exact .inl this
  · next s l hp =>
    simp only [Bool.and_eq_true, Option.any_eq_true, beq_iff_eq, decide_eq_true_eq, G.set_ok, HashSet.contains_ofList,
      List.contains_iff_mem] at this
    obtain ⟨⟨hl, ht⟩, ks, hs, hd⟩ := this
    exact .inr ⟨s, l, hp, hl, ht, ks, hs, hd⟩

/-- The links on the ways of an answer are links of the ledger. -/
theorem parent_mem {t s : State} {k : Mark} {l : Link} (h : a.marks[t]? = some k) (hp : k.parent = some (s, l)) :
    l ∈ G.ledger.links := by
  have := List.all_eq_true.1 a.parts.2.1 _ (HashMap.mem_toList_iff_getElem?_eq_some.2 h)
  simp only [hp, Bool.and_eq_true, G.set_ok, HashSet.contains_ofList, List.contains_iff_mem] at this
  exact this.1.1

/-- **Sound.** What is marked is reached, in as many links as the mark says, as soon as those links are true. -/
theorem sound (hW : ∀ (t : State) (k : Mark) s l, a.marks[t]? = some k → k.parent = some (s, l) → W l)
    {t : State} {k : Mark} (h : a.marks[t]? = some k) : ReachIn q W starts k.depth t := by
  obtain ⟨n, hn⟩ : ∃ n, k.depth = n := ⟨_, rfl⟩
  induction n generalizing t k with
  | zero =>
    rcases a.mark h with ⟨-, hs⟩ | ⟨_, _, -, -, -, _, -, hd⟩
    · rw [hn]; exact .here hs
    · omega
  | succ n ih =>
    rcases a.mark h with ⟨h0, -⟩ | ⟨s, l, hp, -, ht, ks, hs, hd⟩
    · omega
    · rw [← hd]; exact .hop (ih hs (by omega)) (hW t k s l h hp) ht

/-- A hole-free answer has each true link that a walk can take from its states. -/
theorem has_link (hc : a.complete = true) (ha : Accounted G.ledger a.rels W) {s t : State} {l : Link}
    (hs : s ∈ a.states) (hl : W l) (ht : Takes q s t l) : l ∈ G.ledger.links := by
  refine (ha l hl (a.followed hs ht)).resolve_right ?_
  rintro ⟨h, hh, hv⟩
  obtain ⟨-, w, hw, hp, hr, hn, -⟩ := ht
  simp only [complete, holes, List.isEmpty_iff, List.filter_eq_nil_iff] at hc
  simp only [Hole.covers, Bool.and_eq_true, beq_iff_eq] at hv
  refine hc h hh (List.any_eq_true.2 ⟨w, hw, ?_⟩)
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
  refine ⟨(hv.1.1.trans hr).symm, s, hs, hp, ?_⟩
  cases hb : w.back <;> simp_all [Wire.given, Hole.side, Link.near]

private theorem least' (hW : ∀ {s t l}, s ∈ a.states → W l → Takes q s t l → l ∈ G.ledger.links) {n : Nat} {t : State}
    (r : ReachIn q W starts n t) : ∃ k, a.marks[t]? = some k ∧ k.depth ≤ n := by
  induction r with
  | here hs =>
    have := List.all_eq_true.1 a.parts.1 _ hs
    simp only [Option.any_eq_true, beq_iff_eq] at this
    obtain ⟨k, h, hd⟩ := this; exact ⟨k, h, by omega⟩
  | @hop n s t l _ hl ht ih =>
    obtain ⟨k, h, hd⟩ := ih
    have hm := hW (a.mem_states.2 ⟨k, h⟩) hl ht
    have := List.all_eq_true.1 (List.all_eq_true.1 a.parts.2.2 _ (HashMap.mem_toList_iff_getElem?_eq_some.2 h))
      (l, t) (G.mem_next.2 ⟨hm, ht⟩)
    simp only [Option.any_eq_true, decide_eq_true_eq] at this
    obtain ⟨kt, h', hd'⟩ := this; exact ⟨kt, h', by omega⟩

/-- **Nearest.** No known way to a state is shorter than its mark says, with holes or without. -/
theorem least {n : Nat} {t : State} (r : ReachIn q (· ∈ G.ledger.links) starts n t) :
    ∃ k, a.marks[t]? = some k ∧ k.depth ≤ n := a.least' (fun _ h _ => h) r

/-- **Complete.** Each way through the code ends at a mark that is not further than the way is long. -/
theorem all (hc : a.complete = true) (ha : Accounted G.ledger a.rels W) {n : Nat} {t : State}
    (r : ReachIn q W starts n t) : ∃ k, a.marks[t]? = some k ∧ k.depth ≤ n :=
  a.least' (fun hs hl ht => a.has_link hc ha hs hl ht) r

/-- What a hole-free answer lacks, the code lacks. For "unused", "never" and "there is no way around". -/
theorem not_reached (hc : a.complete = true) (ha : Accounted G.ledger a.rels W) {t : State} (h : t ∉ a.states) :
    ¬ Reach q W starts t := fun ⟨_, r⟩ =>
  h (a.mem_states.2 ((a.all hc ha r).imp fun _ x => x.1))

/-- **From the readers to the answer.** If each part that the answer names tells the truth about its unit, then what a
complete answer lacks, no unit of the code has. Nothing is asked about a part that is not named. -/
theorem true_of_given (hc : a.complete = true) (W : String → World)
    (ht : ∀ p ∈ a.given, p.True G.ledger.inGroup (W p.unit)) {t : State} (h : t ∉ a.states) :
    ¬ Reach q (fun l => ∃ u ∈ G.ledger.units, W u l) starts t :=
  a.not_reached hc (G.ledger.accounted _ W ht) h

/-- A dead end of a hole-free answer is one in the code: "no check reads this file". -/
theorem dead_end (hc : a.complete = true) (ha : Accounted G.ledger a.rels W) {s : State} (hs : s ∈ a.states)
    (h : G.next q s = []) : ∀ t l, W l → ¬ Takes q s t l := fun t l hl ht => by
  have := (G.mem_next (q := q)).2 ⟨a.has_link hc ha hs hl ht, ht⟩
  simp [h] at this

end Answer

end Mitos
