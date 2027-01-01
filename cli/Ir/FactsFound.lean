module

public import Ir.Facts

public section

/-! # Nothing that can happen is missing in the facts: the proof

It starts from what can happen in the program (`Only`), and uses `only_found`. `Sound` is what the driver asks for before it uses an answer.
-/

namespace Ir.Program
open Std Told

/-- From one function to another one, or to something that is not known, also through what a library got. -/
inductive Leads (P : Program) : String → String → String → Prop
  | one {a b w} : Only.Only P.rules (.of P.units) P.units (.goes a b w) → Leads P a b w
  | box {a x b w v} : Leads P a x v → isBox x = true → Only.Only P.rules (.of P.units) P.units (.goes x b w) → Leads P a b w

/-- The check took the answer, and the table of the boxes is whole. -/
structure Sound (P : Program) (I : Index P.ans) : Prop where
  closed : Only.closed P.rules (.of P.units) P.ans P.units = true
  whole : whole I = true

variable {P : Program} {I : Index P.ans} (G : Sound P I)
include G

theorem goes_in {a b w} (h : Only.Only P.rules (.of P.units) P.units (.goes a b w)) : (b, w) ∈ I.from' a :=
  (I.from_ok a b w).2 (HashSet.contains_iff_mem.1 (Only.only_found _ _ G.closed h))

theorem leads_in {a b w} (h : Leads P a b w) : (b, w) ∈ I.from' a ∨ ∃ x v set, (x, v) ∈ I.from' a ∧ isBox x = true ∧ I.beyond[x]? = some set ∧ (b, w) ∈ set := by
  have k := G.whole
  simp only [Program.whole, Bool.and_eq_true, List.all_eq_true, HashSet.contains_iff_mem, HashSet.mem_toList, Bool.or_eq_true, Bool.not_eq_true'] at k
  induction h with
  | one h => exact .inl (goes_in G h)
  | @box x b w v _ hx h ih =>
    have hb := goes_in G h
    rcases ih with ih | ⟨y, v', set, hy, by', hs, ih⟩
    · have c := (k.1 (_, x, v) ((I.from_ok _ x v).1 ih)).resolve_left (by simp [hx])
      obtain ⟨set, hs⟩ := Option.isSome_iff_exists.1 ((HashMap.isSome_getElem?_eq_contains (m := I.beyond) (a := x)).trans c)
      exact .inr ⟨x, v, set, ih, hx, hs, (k.2 (x, set) (HashMap.mem_toList_iff_getElem?_eq_some.2 hs)).1 _ hb⟩
    · exact .inr ⟨y, v', set, hy, by', hs, ((k.2 (y, set) (HashMap.mem_toList_iff_getElem?_eq_some.2 hs)).2 _ ih).resolve_left (by simp [hx]) _ hb⟩

theorem ways_all {a b w} (h : Leads P a b w) (n : isBox b = false) : (b, w) ∈ ways I a := by
  rcases leads_in G h with h | ⟨x, v, set, h, hx, hs, hb⟩
  · exact List.mem_flatMap.2 ⟨_, h, by simp [n]⟩
  · refine List.mem_flatMap.2 ⟨_, h, ?_⟩
    simp only [hx, ite_true, List.mem_filter, HashSet.mem_toList, HashMap.getD_eq_getD_getElem?, hs, Option.getD_some]
    exact ⟨hb, by simp [n]⟩

theorem of_way {a b w} {f : String → Cli.Fact} (h : Leads P a b w) (na : isBox a = false) (nb : isBox b = false) (hf : ∀ unit, f unit ∈ ofWay P (sites P.units) unit a (b, w)) :
    ∃ unit, f unit ∈ P.facts I := by
  have ha : a ∈ P.srcs := by
    have : ∃ y v, (y, v) ∈ I.from' a := by
      rcases leads_in G h with h | ⟨x, v, _, h, _⟩
      · exact ⟨_, _, h⟩
      · exact ⟨_, _, h⟩
    obtain ⟨y, v, hy⟩ := this
    exact mem_once.2 (List.mem_filterMap.2 ⟨(a, y, v), HashSet.mem_toList.2 ((I.from_ok a y v).1 hy), by simp [na]⟩)
  exact ⟨_, List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, List.mem_append_left _ (List.mem_flatMap.2 ⟨_, ways_all G h nb, hf _⟩)⟩)⟩

/-- **Where a function leads is a link.** Two functions with one name are one thing. -/
theorem facts_leads {a b w} (h : Leads P a b w) (na : isBox a = false) (nb : isBox b = false) (d : b ≠ dark) :
    P.shown a = P.shown b ∨ ∃ unit at', link unit "uses" (P.shown a) (P.shown b) at' ∈ P.facts I := by
  by_cases e : P.shown a = P.shown b
  · exact .inl e
  obtain ⟨u, h⟩ := of_way G (f := fun unit => link unit "uses" (P.shown a) (P.shown b) (P.place a b)) h na nb fun unit => by simp [ofWay, d, e]
  exact .inr ⟨u, _, h⟩

/-- **And where it leads to something that is not known, it has a hole.** Where that is the call of a method, the hole leads to what has its name. -/
theorem facts_open {a w} (h : Leads P a dark w) (na : isBox a = false) : ∀ r ∈ ends (sites P.units) a w, ∃ unit why, hole unit "uses" (.name (P.shown a)) r why ∈ P.facts I := by
  intro r hr
  obtain ⟨u, h⟩ := of_way G (f := fun unit => hole unit "uses" (.name (P.shown a)) r (w ++ match P.cause a w with | some w => ": " ++ w | none => "")) h na (by simp [isBox])
    fun unit => by simp only [ofWay, ite_true]; exact List.mem_map_of_mem hr
  exact ⟨u, _, h⟩

omit G in
theorem ends_some (T : Sites) (a w : String) : ends T a w ≠ [] := by unfold ends; split <;> simp_all

/-! ### What a reader could not say -/

omit G in
theorem by_end {n : Name} {u : Unit} {F : Fn} (hu : u ∈ P.units) (hF : F ∈ u.fns) (own : u.name = F.name.unit)
    (e : n = F.name ∨ n.text = "" ∧ (n.word ≠ "" ∧ n.word = F.name.word ∨ n.word = "" ∧ n.unit = F.name.unit)) (t : F.name.text ≠ "")
    (w : n.text = "" → n.word ≠ "" → n.word ∈ P.words) : Covers (P.facts I) (P.end' n) (P.shown F.name.text) := by
  unfold end'
  rcases e with rfl | ⟨t', e⟩
  · simp only [ne_eq, t, not_false_eq_true, ite_true]; rfl
  simp only [t', ne_eq, not_true_eq_false, ite_false]
  rcases e with ⟨k, e⟩ | ⟨k, e⟩
  · simp only [k, not_false_eq_true, ite_true]
    refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨n.word, w t' k, rfl⟩))), mem_once.2 (List.mem_append_left _ (List.mem_map.2 ⟨F, ?_, rfl⟩))⟩
    rw [mem_group]; exact ⟨List.mem_flatMap.2 ⟨u, hu, hF⟩, e.symm⟩
  · simp only [k, not_true_eq_false, ite_false]
    split
    · rw [e, ← own]
      exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨u, hu, rfl⟩)))), mem_once.2 (List.mem_append_left _ (List.mem_map.2 ⟨F, hF, rfl⟩))⟩
    · trivial

omit G in
theorem by_src {n : Name} {u : Unit} {F : Fn} (hu : u ∈ P.units) (hF : F ∈ u.fns) (e : n.text = "" ∨ n = F.name) : Covers (P.facts I) (P.src' u n) (P.shown F.name.text) := by
  unfold src'
  by_cases t : n.text = ""
  · simp only [t, ite_true]
    exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨u, hu, rfl⟩)))), mem_once.2 (List.mem_append_left _ (List.mem_map.2 ⟨F, hF, rfl⟩))⟩
  · simp only [t, ite_false]; rw [e.resolve_left t]; rfl

omit G in
theorem of_unit {u : Unit} {f} (hu : u ∈ P.units) (h : f ∈ P.ofUnit u) : f ∈ P.facts I := List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨u, hu, h⟩))

omit G in
/-- **A gap of a reader is a hole in each relation, from where it is to each function that it can lead to.** -/
theorem facts_gap {u v g rel F H} (hu : u ∈ P.units) (hg : g ∈ u.gaps) (hr : rel ∈ P.rels) (hF : F ∈ u.fns) (at' : g.src.text = "" ∨ g.src = F.name)
    (hv : v ∈ P.units) (hH : H ∈ v.fns) (own : v.name = H.name.unit) (t : H.name.text ≠ "")
    (to : g.dst = [] ∨ ∃ n ∈ g.dst, n = H.name ∨ n.text = "" ∧ (n.word ≠ "" ∧ n.word = H.name.word ∨ n.word = "" ∧ n.unit = H.name.unit)) :
    Told (P.facts I) rel (P.shown F.name.text) (P.shown H.name.text) := by
  have ⟨r, hr', c⟩ : ∃ r ∈ (if g.dst = [] then [Mitos.Region.any] else g.dst.map P.end'), Covers (P.facts I) r (P.shown H.name.text) := by
    rcases to with e | ⟨n, hn, e⟩
    · exact ⟨.any, by simp [e], trivial⟩
    refine ⟨P.end' n, by rw [ite_eq_right (List.ne_nil_of_mem hn)]; exact List.mem_map_of_mem hn, by_end hv hH own e t fun t' w' => ?_⟩
    exact mem_once.2 (List.mem_flatMap.2 ⟨u, hu, List.mem_filterMap.2 ⟨n, List.mem_append_left _ (List.mem_flatMap.2 ⟨g, hg, hn⟩), by simp [t', w']⟩⟩)
  refine told_hole (of_unit hu (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, List.mem_flatMap.2 ⟨rel, hr, List.mem_map.2 ⟨r, hr', rfl⟩⟩⟩)))) (by_src hu hF at') c

omit G in
/-- **A name that the compiler does not resolve is a hole to each function with this word.** -/
theorem facts_written {u v r rel F H} (hu : u ∈ P.units) (hg : r ∈ u.refs) (hr : rel ∈ P.rels) (hF : F ∈ u.fns) (at' : r.src.text = "" ∨ r.src = F.name)
    (hv : v ∈ P.units) (hH : H ∈ v.fns) (own : v.name = H.name.unit) (t : H.name.text ≠ "") (e : r.dst.text = "") (w : r.dst.word ≠ "") (same : r.dst.word = H.name.word) :
    Told (P.facts I) rel (P.shown F.name.text) (P.shown H.name.text) := by
  refine told_hole (of_unit hu (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hg, by rw [ref, ite_eq_left e]; exact List.mem_map.2 ⟨rel, hr, rfl⟩⟩))))) (by_src hu hF at') ?_
  refine by_end hv hH own (.inr ⟨e, .inl ⟨w, same⟩⟩) t fun _ _ => ?_
  exact mem_once.2 (List.mem_flatMap.2 ⟨u, hu, List.mem_filterMap.2 ⟨r.dst, List.mem_append_right _ (List.mem_map_of_mem hg), by simp [e, w]⟩⟩)

/-- info: 'Ir.Program.facts_leads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_leads
/-- info: 'Ir.Program.facts_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_gap
/-- info: 'Ir.Program.facts_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_written

end Ir.Program
