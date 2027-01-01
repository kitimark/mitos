module

public import Cli.Ask
public import Cli.Proofs.Unique
public import Cli.Proofs.Programs
public import Mitos.Search
import all Cli.Found.Basic
import all Cli.Start
import all Cli.Names
import all Cli.Walked
import all Cli.Ask
import all Cli.Programs
import all Cli.Proofs.Programs
import all Cli.Proofs.Names

public section

/-!
# What `mitos ask` lists

From the names that it prints as `given` to the list that it prints as `reached`.
-/

namespace Cli
open Mitos Std

/-- Each of the points of a thing is seen as it. -/
theorem pointsOf_shown {s t : State} (h : shownState (shownState s) = shownState s) (ht : t ∈ pointsOf s) : shownState t = shownState s := by
  have hp : onePoint (onePoint s.point) = onePoint s.point := congrArg State.point h
  have hc := cutOff_plain hp
  simp only [pointsOf, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ht
  obtain ⟨x, hx, rfl⟩ := ht
  simp only [shownState, State.mk.injEq, and_true]
  rcases hx with rfl | rfl | rfl | rfl
  · simpa using hp
  · exact onePoint_mark _
  · exact (onePoint_inOwn hc).trans hp
  · rw [← String.append_assoc]; exact (onePoint_inOwn (cutOff_own_mark _)).trans (onePoint_mark _)

/-- Of the points of a thing that a walk came to, one is shown. -/
theorem exists_shown (m : Marks) {s : State} {k : Mark} (h : shownState (shownState s) = shownState s) (hs : m[s]? = some k) :
    ∃ u k', m[u]? = some k' ∧ shownState u = shownState s ∧ isShown m u = true := by
  by_cases hd : isShown m s = true
  · exact ⟨s, k, hs, rfl, hd⟩
  · simp only [isShown, Bool.not_eq_true, List.all_eq_false] at hd
    obtain ⟨t, ht, hb⟩ := hd
    split at hb
    · next b a hb' ha =>
      cases hs.symm.trans ha
      have he := pointsOf_shown h ht
      have hlt : b.depth < k.depth ∨ b.depth = k.depth ∧ t.point.length < s.point.length := by
        have hb : b.before t k s = true := by cases h : b.before t k s <;> simp [h] at hb ⊢
        simpa only [Mark.before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using hb
      obtain ⟨u, k', h1, h2, h3⟩ := exists_shown m (s := t) (he ▸ h) hb'
      exact ⟨u, k', h1, h2.trans he, h3⟩
    · simp at hb
termination_by (k.depth, s.point.length)
decreasing_by
  rcases hlt with h | ⟨h, h'⟩
  · exact Prod.Lex.left _ _ h
  · rw [h]; exact Prod.Lex.right _ h'

/-- **`mitos ask` never stops at its own check, and what a COMPLETE answer does not list, nothing that runs from the start comes to.** `T u` is what
is true in the unit `u`, and `has i` are the names in program `i`. Three things are asked: each source that the answer names tells the truth, so does each part that
nobody signs, and no program has names together of which a reader says so (`Wired.Apart`). An answer with holes says the same if none of them hides a link that nobody found: that is
what "none, unless …" rests on. What a library got (`library`) is in the walk, and no answer lists it. `code at the start` is `code` in what is printed. `h1` is the one thing that
the text of a mark does not give: no point has it twice. -/
theorem Wired.walk_sound {ι : Type} {has : ι → Name → Prop} (w : Wired) (start : State) (back : Bool) : ∃ out : Walked, w.walk start back = pure out ∧
    (∀ T : String → World,
      (out.answer.complete = true ∨ ∀ o ∈ out.answer.holes, ∀ l, (∃ u ∈ w.graph.ledger.units, T u l) → o.covers w.graph.ledger.inGroup l = true → l ∈ w.graph.ledger.links) →
      (∀ p ∈ w.graph.ledger.parts, (∃ who ∈ p.who, who ∈ out.given) → p.True w.graph.ledger.inGroup (T p.unit)) →
      (∀ p ∈ w.graph.ledger.parts, p.who = [] → p.True w.graph.ledger.inGroup (T p.unit)) → w.Apart has →
      ∀ t, (h1 : shownState (shownState t) = shownState t) → shownState t ≠ start → (shownState t).point ≠ library → (back = true → isPart start (shownState t) = false) → shownState t ∉ out.reached →
        ∀ i, ¬ Runs (w.query back) (fun l => ∃ u ∈ w.graph.ledger.units, T u l) w.staying has (w.config.begin (w.from_ back [start])) i t) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (ask_isSome w.graph (w.asks (w.from_ back [start]) [] back).query (w.asks (w.from_ back [start]) [] back).starts)
  unfold Wired.walk
  dsimp only
  rw [ha]
  refine ⟨_, rfl, fun T hc hn hs hap t h1 hne hlib hpart ht i hr => ?_⟩
  obtain ⟨-, -, x, hx, -, -, y, hy, hxy, -⟩ := w.asks_reach hap (B := []) (many := false) (fun _ h => h) hr
  have hi : ∀ o ∈ a.holes, ∀ l, (∃ u ∈ w.graph.ledger.units, T u l) → o.covers w.graph.ledger.inGroup l = true → l ∈ w.graph.ledger.links := hc.elim
    (fun hc o ho => by simp [List.isEmpty_iff.1 (show a.holes.isEmpty = true from hc)] at ho) id
  suffices ∃ s ∈ a.states, ∃ l u, (∃ u ∈ w.graph.ledger.units, T u l) ∧ l ∉ w.graph.ledger.links ∧ Takes (w.asks (w.from_ back [start]) [] back).query s u l ∧
      ∃ o ∈ a.holes, o.covers w.graph.ledger.inGroup l = true by
    obtain ⟨_, _, l, _, hl, hk, _, o, ho, hv⟩ := this
    exact hk (hi o ho l hl hv)
  refine a.behind (w.graph.ledger.accounted _ T fun p hp => ?_) (t := y) (.of_mem hx hxy) fun hm => ht ?_
  · have hp' := (List.mem_filter.1 hp).1
    cases hw : p.who with
    | nil => exact hs p hp' hw
    | cons who _ => exact hn p hp' ⟨who, by simp [hw], mem_unique.2 (List.mem_flatMap.2 ⟨p, hp, by simp [hw]⟩)⟩
  · have near {s : State} (h : s ∈ a.states) : s ∈ a.nearest.map (·.1) := by
      simp only [Answer.states, List.mem_map] at h
      obtain ⟨x, hx, rfl⟩ := h
      simp only [Answer.nearest, List.mem_map, List.mem_mergeSort]
      exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    -- What is listed for `t` is the nearest of its points that the walk came to.
    obtain ⟨k, hk⟩ := a.mem_states.1 hm
    obtain ⟨s, k', hs, he, hv⟩ := exists_shown a.marks (by rw [hy.shown]; exact h1) hk
    obtain ⟨⟨_, d⟩, hd, rfl⟩ := List.mem_map.1 (near (a.mem_states.2 ⟨k', hs⟩))
    simp only [Walked.reached, Answer.seen, List.mem_filter, Bool.and_true]
    refine ⟨List.mem_map.2 ⟨(shownState t, d), List.mem_filterMap.2 ⟨_, hd, ?_⟩, rfl⟩, by cases back <;> simp_all⟩
    exact (ite_eq_left hv).trans (congrArg (fun x => some (x, d)) (he.trans hy.shown))

/-- info: 'Cli.Wired.walk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wired.walk_sound

end Cli
