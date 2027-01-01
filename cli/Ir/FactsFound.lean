module

public import Ir.Facts

public section

/-! # Nothing that can happen is missing in the facts: the proof

It starts from what can happen in the program (`Only`), and uses `only_found`. The driver uses an answer only if `closed` takes it.
-/

namespace Ir.Program
open Std Told

theorem of_way {P : Program} (closed : Only.closed P.rules (.of P.units) P.ans P.units = true) {a b w} (h : Only.Only P.rules (.of P.units) P.units (.goes a b w))
    {f : String → Cli.Fact} (hf : ∀ unit, f unit ∈ ofWay P (sites P.units) unit a b w) : ∃ unit, f unit ∈ P.facts :=
  ⟨_, List.mem_append_right _ (List.mem_flatMap.2 ⟨(a, b, w), HashSet.mem_toList.2 (HashSet.contains_iff_mem.1 (Only.only_found _ _ closed h)), List.mem_append_left _ (hf _)⟩)⟩

/-- **Each way that can happen is a link.** Two functions with one name are one thing. So a walk over these facts comes to all that a walk over the program comes to. -/
theorem facts_way {P : Program} (closed : Only.closed P.rules (.of P.units) P.ans P.units = true) {a b w}
    (h : Only.Only P.rules (.of P.units) P.units (.goes a b w)) (d : b ≠ dark) :
    P.name a = P.name b ∨ ∃ unit at', link unit (rel a b) (P.name a) (P.name b) at' ∈ P.facts := by
  by_cases e : P.name a = P.name b
  · exact .inl e
  obtain ⟨u, h⟩ := of_way closed h (f := fun unit => link unit (rel a b) (P.name a) (P.name b) (P.place a b)) fun unit => by simp [ofWay, d, e]
  exact .inr ⟨u, _, h⟩

/-- **And one to something that is not known is a hole** from there. Where that is the call of a method, the hole leads to what has its name. -/
theorem facts_open {P : Program} (closed : Only.closed P.rules (.of P.units) P.ans P.units = true) {a w}
    (h : Only.Only P.rules (.of P.units) P.units (.goes a dark w)) : ∀ r ∈ ends (sites P.units) a w, ∃ unit why, hole unit (rel a dark) (.name (P.name a)) r why ∈ P.facts := by
  intro r hr
  obtain ⟨u, h⟩ := of_way closed h (f := fun unit => hole unit (rel a dark) (.name (P.name a)) r (w ++ match P.cause a w with | some w => ": " ++ w | none => ""))
    fun unit => by simp only [ofWay, ite_true]; exact List.mem_map_of_mem hr
  exact ⟨u, _, h⟩

theorem ends_some (T : Sites) (a w : String) : ends T a w ≠ [] := by unfold ends; split <;> simp_all

variable {P : Program}

/-! ### What a reader could not say -/

theorem by_end {n : Name} {u : Unit} {F : Fn} (hu : u ∈ P.units) (hF : F ∈ u.fns) (own : u.name = F.name.unit)
    (e : n = F.name ∨ n.text = "" ∧ (n.word ≠ "" ∧ n.word = F.name.word ∨ n.word = "" ∧ n.unit = F.name.unit)) (t : F.name.text ≠ "")
    (w : n.text = "" → n.word ≠ "" → n.word ∈ P.words) : Covers P.facts (P.end' n) (P.shown F.name.text) := by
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

theorem by_src {n : Name} {u : Unit} {F : Fn} (hu : u ∈ P.units) (hF : F ∈ u.fns) (e : n.text = "" ∨ n = F.name) : Covers P.facts (P.src' u n) (P.shown F.name.text) := by
  unfold src'
  by_cases t : n.text = ""
  · simp only [t, ite_true]
    exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨u, hu, rfl⟩)))), mem_once.2 (List.mem_append_left _ (List.mem_map.2 ⟨F, hF, rfl⟩))⟩
  · simp only [t, ite_false]; rw [e.resolve_left t]; rfl

theorem of_unit {u : Unit} {f} (hu : u ∈ P.units) (h : f ∈ P.ofUnit u) : f ∈ P.facts := List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨u, hu, h⟩))

/-- **A gap of a reader is a hole in each relation, from where it is to each function that it can lead to.** -/
theorem facts_gap {u v g rel F H} (hu : u ∈ P.units) (hg : g ∈ u.gaps) (hr : rel ∈ P.rels) (hF : F ∈ u.fns) (at' : g.src.text = "" ∨ g.src = F.name)
    (hv : v ∈ P.units) (hH : H ∈ v.fns) (own : v.name = H.name.unit) (t : H.name.text ≠ "")
    (to : g.dst = [] ∨ ∃ n ∈ g.dst, n = H.name ∨ n.text = "" ∧ (n.word ≠ "" ∧ n.word = H.name.word ∨ n.word = "" ∧ n.unit = H.name.unit)) :
    Told P.facts rel (P.shown F.name.text) (P.shown H.name.text) := by
  have ⟨r, hr', c⟩ : ∃ r ∈ (if g.dst = [] then [Mitos.Region.any] else g.dst.map P.end'), Covers P.facts r (P.shown H.name.text) := by
    rcases to with e | ⟨n, hn, e⟩
    · exact ⟨.any, by simp [e], trivial⟩
    refine ⟨P.end' n, by rw [ite_eq_right (List.ne_nil_of_mem hn)]; exact List.mem_map_of_mem hn, by_end hv hH own e t fun t' w' => ?_⟩
    exact mem_once.2 (List.mem_flatMap.2 ⟨u, hu, List.mem_filterMap.2 ⟨n, List.mem_append_left _ (List.mem_flatMap.2 ⟨g, hg, hn⟩), by simp [t', w']⟩⟩)
  refine told_hole (of_unit hu (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, List.mem_flatMap.2 ⟨rel, hr, List.mem_map.2 ⟨r, hr', rfl⟩⟩⟩)))) (by_src hu hF at') c

/-- **A name that the compiler does not resolve is a hole to each function with this word.** -/
theorem facts_written {u v r rel F H} (hu : u ∈ P.units) (hg : r ∈ u.refs) (hr : P.refs r.how = some rel) (hF : F ∈ u.fns) (at' : r.src.text = "" ∨ r.src = F.name)
    (hv : v ∈ P.units) (hH : H ∈ v.fns) (own : v.name = H.name.unit) (t : H.name.text ≠ "") (e : r.dst.text = "") (w : r.dst.word ≠ "") (same : r.dst.word = H.name.word) :
    Told P.facts rel (P.shown F.name.text) (P.shown H.name.text) := by
  refine told_hole (of_unit hu (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hg, by rw [ref, ite_eq_left e]; rw [hr]; exact List.mem_singleton.2 rfl⟩))))) (by_src hu hF at') ?_
  refine by_end hv hH own (.inr ⟨e, .inl ⟨w, same⟩⟩) t fun _ _ => ?_
  exact mem_once.2 (List.mem_flatMap.2 ⟨u, hu, List.mem_filterMap.2 ⟨r.dst, List.mem_append_right _ (List.mem_map_of_mem hg), by simp [e, w]⟩⟩)

/-- info: 'Ir.Program.facts_way' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_way
/-- info: 'Ir.Program.facts_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_gap
/-- info: 'Ir.Program.facts_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_written

end Ir.Program
