module

public import Cli.Proofs.Lead
public import Cli.Proofs.Walk
import all Cli.Graded
import all Cli.Start
import all Cli.Names
import all Cli.Lead
import all Cli.Walked
import all Cli.Programs
import all Cli.Proofs.Names
import all Cli.Proofs.Programs
import all Cli.Proofs.Walk

public section

/-!
# A hole at the start is in the answer

If the values of a part of the project are too many to follow, the reader stops and has one hole from each name there to anything (`Ir.Cut`). Here it is proved that no answer about
such a name is then complete: not the list, not the one of the code by itself, and no "no" of `--to`. It needs nothing of the one who stopped.
-/

namespace Cli
open Mitos Std

/-- This hole is at the name of the state, for a link that the question can follow from there. -/
def Wired.AtHole (w : Wired) (q : Query) (o : Hole) (s : State) : Prop :=
  (∃ p ∈ w.graph.ledger.parts, o ∈ p.holes) ∧ ∃ x ∈ q.wires, x.source = s.point ∧ x.rel = o.rel ∧ (o.side x.given).has w.graph.ledger.inGroup s.name = true

/-- The question begins at the thing itself, or at its point with the mark of the program, and that one has the same wires. -/
theorem Wired.asks_at {ι : Type} {has : ι → Name → Prop} {w : Wired} (hap : w.Apart has) {A B : List State} {back many : Bool} {s : State} (hs : s ∈ A) {i : ι} (hi : has i s.name) :
    ∃ y ∈ (w.asks A B back many).starts, y.name = s.name ∧
      ∀ x ∈ (w.query back).wires, x.source = s.point → ∃ z ∈ (w.asks A B back many).query.wires, z.source = y.point ∧ z.rel = x.rel ∧ z.given = x.given := by
  have hb : s ∈ w.config.begin A := List.mem_append_left _ hs
  rcases w.asks_cases A B back many with he | ⟨c, -, hall, he⟩
  · rw [he]
    exact ⟨s, hb, rfl, fun x hx h => ⟨x, hx, h, rfl, rfl⟩⟩
  · obtain ⟨-, -, hcut⟩ := w.scope_ok hap (hall s hs).2
    rw [he]
    refine ⟨s.tagged inOwn, List.mem_filter.2 ⟨List.mem_map.2 ⟨s, hb, rfl⟩, ?_⟩, rfl, fun x hx h => ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩), ?_, rfl, rfl⟩⟩
    · simp [Query.inside, w.skip_query, State.tagged, hcut i hi _ hi]
    · simp [Scope.near, State.tagged, h]

/-- The same for the other end, if one program can have both. -/
theorem Wired.asks_goal {ι : Type} {has : ι → Name → Prop} {w : Wired} (hap : w.Apart has) {A B : List State} {back many : Bool} {s t : State} (hs : s ∈ A) (ht : t ∈ B) {i : ι}
    (hi : has i s.name) (hj : has i t.name) : t ∈ (w.asks A B back many).goals ∧ ∀ x ∈ (w.query back).flip.wires, x ∈ (w.asks A B back many).query.flip.wires := by
  have hb : t ∈ w.config.begin B := List.mem_append_left _ ht
  rcases w.asks_cases A B back many with he | ⟨c, -, hall, he⟩
  · rw [he]; exact ⟨hb, fun _ h => h⟩
  · obtain ⟨-, -, hcut⟩ := w.scope_ok hap (hall s hs).2
    rw [he]
    refine ⟨List.mem_filter.2 ⟨List.mem_append_left _ hb, ?_⟩, fun x hx => ?_⟩
    · simp [Query.inside, w.skip_query, hcut i hi _ hj]
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact List.mem_map.2 ⟨y, List.mem_append_left _ hy, rfl⟩

/-- **An answer names each hole that is at its start.** -/
theorem hole_at_start {G : Graph} {q : Query} {starts : List State} (a : Answer G q starts) {y : State} (hy : y ∈ starts) {o : Hole} (ho : o ∈ G.ledger.holes a.rels)
    {z : Wire} (hz : z ∈ q.wires) (hs : z.source = y.point) (hr : z.rel = o.rel) (hc : (o.side z.given).has G.ledger.inGroup y.name = true) : o ∈ a.holes := by
  refine List.mem_filter.2 ⟨ho, List.any_eq_true.2 ⟨z, hz, ?_⟩⟩
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
  exact ⟨hr, y, a.mem_states_iff.2 ⟨0, .here hy⟩, hs, hc⟩

theorem mem_holes {L : Ledger} {rels : List String} {o : Hole} (h : ∃ p ∈ L.parts, o ∈ p.holes) : o ∈ L.holes rels :=
  let ⟨p, hp, ho⟩ := h; List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, ho⟩)

/-- **No list is complete that starts at such a hole**, and neither is the one of what the code comes to by itself. -/
theorem Wired.walk_cut {ι : Type} {has : ι → Name → Prop} (w : Wired) (hap : w.Apart has) (start : State) (back : Bool) {i : ι} (hi : has i start.name) {o : Hole}
    (ho : w.AtHole (w.query back) o start) :
    ∃ out : Walked, w.walk start back = pure out ∧ o ∈ out.answer.holes ∧ out.answer.complete = false ∧ o ∈ out.alone.answer.holes ∧ out.alone.answer.complete = false := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (ask_isSome w.graph (w.asks (w.from_ back [start]) [] back).query (w.asks (w.from_ back [start]) [] back).starts)
  obtain ⟨hp, x, hx, hxs, hxr, hxc⟩ := ho
  have hm : start ∈ w.from_ back [start] := by
    cases back
    · exact List.mem_singleton.2 rfl
    · exact w.mem_withParts.2 (by simp)
  obtain ⟨y, hy, hn, hw⟩ := w.asks_at hap (B := []) (back := back) (many := false) hm hi
  obtain ⟨z, hz, hzs, hzr, hzg⟩ := hw x hx hxs
  have h1 : o ∈ a.holes := hole_at_start a hy (mem_holes hp) hz hzs (hzr.trans hxr) (by rw [hzg, hn]; exact hxc)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (ask_isSome (a.strong (!ofLibrary ·) a.holes) (w.asks (w.from_ back [start]) [] back).query (w.asks (w.from_ back [start]) [] back).starts)
  have h2 : o ∈ b.holes := hole_at_start b hy (by simp [Answer.strong, Graph.of, Ledger.holes, h1]) hz hzs (hzr.trans hxr) (by
    rw [hzg, hn]; simpa [Answer.strong, Graph.of] using hxc)
  have full {hs : List Hole} (h : o ∈ hs) : hs.isEmpty = false := by cases hs <;> simp_all
  unfold Wired.walk
  dsimp only
  rw [ha]
  refine ⟨_, rfl, h1, full h1, ?_, ?_⟩ <;> simp only [Walked.alone, hb, Option.map_some]
  · exact h2
  · exact full h2

/-- **No "no" between two such names**, whatever else is known of them. -/
theorem Wired.decide_cut {ι : Type} {has : ι → Name → Prop} {w : Wired} (hap : w.Apart has) {asked goal : String} {A B : List State} {back : Bool} {s t : State} (hs : s ∈ A) (ht : t ∈ B)
    {i : ι} (hi : has i s.name) (hj : has i t.name) {o o' : Hole} (ho : w.AtHole (w.query back) o s) (ho' : w.AtHole (w.query back).flip o' t) {g : List Part} :
    w.decide asked goal A B back ≠ some (.no g) := by
  obtain ⟨hp, x, hx, hxs, hxr, hxc⟩ := ho
  obtain ⟨hp', x', hx', hxs', hxr', hxc'⟩ := ho'
  obtain ⟨y, hy, hn, hw⟩ := w.asks_at hap (A := A) (B := B) (back := back) (many := asked.contains '*') hs hi
  obtain ⟨z, hz, hzs, hzr, hzg⟩ := hw x hx hxs
  obtain ⟨hg, hf⟩ := w.asks_goal hap (back := back) (many := asked.contains '*') hs ht hi hj
  have full {hs : List Hole} {o : Hole} (h : o ∈ hs) : hs.isEmpty = false := by cases hs <;> simp_all
  unfold Wired.decide leads
  generalize w.asks A B back (asked.contains '*') = q at *
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (ask_isSome w.graph q.query q.starts)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (ask_isSome w.graph q.query.flip q.goals)
  have h1 : a.complete = false := full (hole_at_start a hy (mem_holes hp) hz hzs (hzr.trans hxr) (by rw [hzg, hn]; exact hxc))
  have h2 : b.complete = false := full (hole_at_start b hg (mem_holes hp') (hf x' hx') hxs' hxr' hxc')
  simp only [ha, hb, Option.bind_eq_bind, Option.bind_some]
  split
  · simp
  · simp [h1, h2]

end Cli
