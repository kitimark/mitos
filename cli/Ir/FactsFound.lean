module

public import Ir.Facts

public section

/-! # Nothing that can happen is missing in the facts: the proof

It starts from what can happen in the program (`Only`), and uses `only_found`. The driver uses an answer only if `closed` takes it.
-/

namespace Ir.Program
open Std Told

/-- From one box to another one by links, one after the other. -/
inductive Kept (fs : List Cli.Fact) : String → String → Prop
  | here {a} : Kept fs a a
  | more {a b c unit at'} : Kept fs a b → link unit "keeps" b c at' ∈ fs → Kept fs a c

theorem reach_all {next : String → List String} {R : String → Prop} (step : ∀ t, R t → ∀ u ∈ next t, R u) : ∀ n todo seen, (∀ t ∈ todo, R t) → (∀ t ∈ seen, R t) → ∀ t ∈ reach next n todo seen, R t
  | 0, _, _, _, h => by simpa [reach] using h
  | _ + 1, [], _, _, h => by simpa [reach] using h
  | n + 1, t :: todo, seen, h1, h2 => by
    unfold reach
    have ht := h1 t List.mem_cons_self
    split
    · exact reach_all step n todo seen (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) h2
    · refine reach_all step n _ _ (fun x hx => ?_) (fun x hx => ?_)
      · rcases List.mem_append.1 hx with h | h
        · exact step t ht x h
        · exact h1 x (List.mem_cons_of_mem _ h)
      · rcases HashSet.mem_insert.1 hx with h | h
        · exact (by simpa using h) ▸ ht
        · exact h2 x h

variable {P : Program}

/-- What the facts have of the few ways. -/
theorem of_few {a b} (t : P.thin = true) (h : (a, b) ∈ P.few) : ∃ unit, link unit "keeps" (boxName a) (boxName b) "" ∈ P.facts := by
  refine ⟨P.home, List.mem_append_right _ (List.mem_append_left _ ?_)⟩
  rw [ite_eq_left t]; exact List.mem_map.2 ⟨(a, b), h, rfl⟩

theorem of_way (closed : Only.closed P.rules (.of P.units) P.ans P.units = true) {a b w} (h : Only.Only P.rules (.of P.units) P.units (.goes a b w))
    (k : (P.thin && isBox a && isBox b) = false) {f : String → Cli.Fact} (hf : ∀ unit, f unit ∈ ofWay P (sites P.units) unit a b w) : ∃ unit, f unit ∈ P.facts := by
  refine ⟨P.unitOf P.homes a, List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨(a, b, w), HashSet.mem_toList.2 (HashSet.contains_iff_mem.1 (Only.only_found _ _ closed h)), ?_⟩))⟩
  simp only [k, Bool.false_eq_true, ite_false]
  exact List.mem_append_left _ (hf _)

/-- **Each way that can happen is a link, or some links from one box to the next.** Two functions with one name are one thing. So a walk over these facts comes to all that a
walk over the program comes to. -/
theorem facts_way (closed : Only.closed P.rules (.of P.units) P.ans P.units = true) {a b w}
    (h : Only.Only P.rules (.of P.units) P.units (.goes a b w)) (d : b ≠ dark) :
    P.name a = P.name b ∨ (∃ unit at', link unit (rel a b) (P.name a) (P.name b) at' ∈ P.facts) ∨ (isBox a = true ∧ isBox b = true ∧ Kept P.facts (P.name a) (P.name b)) := by
  by_cases e : P.name a = P.name b
  · exact .inl e
  refine .inr ?_
  cases k : (P.thin && isBox a && isBox b) with
  | false =>
    obtain ⟨u, h⟩ := of_way closed h k (f := fun unit => link unit (rel a b) (P.name a) (P.name b) (P.place a b)) fun unit => by simp [ofWay, d, e]
    exact .inl ⟨u, _, h⟩
  | true =>
    simp only [Bool.and_eq_true] at k
    obtain ⟨⟨t, ba⟩, bb⟩ := k
    refine .inr ⟨ba, bb, ?_⟩
    have hg := HashSet.contains_iff_mem.1 (Only.only_found _ _ closed h)
    have t' := t
    simp only [thin, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, HashSet.contains_iff_mem] at t'
    have hx : (P.rep a, P.rep b) ∈ P.boxed :=
      List.mem_filterMap.2 ⟨(a, b, w), HashSet.mem_toList.2 hg, by simp [ba, bb]⟩
    have hm := (mem_group (fun x : String × String => x.1) _ (P.rep a) (P.rep a, P.rep b)).2 ⟨hx, rfl⟩
    cases q : (group (fun x : String × String => x.1) P.boxed)[P.rep a]? with
    | none => rw [HashMap.getD_eq_getD_getElem?, q] at hm; cases hm
    | some xs =>
      rw [HashMap.getD_eq_getD_getElem?, q] at hm
      have hr := (t' (P.rep a, xs) (HashMap.mem_toList_iff_getElem?_eq_some.2 q) _ hm).2
      have := reach_all (R := fun y => Kept P.facts (boxName (P.rep a)) (boxName y)) (fun y hy z hz => by
        obtain ⟨⟨y', z'⟩, hyz, rfl⟩ := List.mem_map.1 hz
        obtain ⟨few, rfl⟩ := (mem_group (fun x : String × String => x.1) _ _ _).1 hyz
        obtain ⟨u, l⟩ := of_few t few
        exact .more hy l) _ [P.rep a] ∅ (fun y hy => by rw [List.mem_singleton.1 hy]; exact .here) (fun y hy => by simp at hy) _ hr
      simpa [name, ba, bb] using this

/-- **And one to something that is not known is a hole** from there. Where that is the call of a method, the hole leads to what has its name. -/
theorem facts_open (closed : Only.closed P.rules (.of P.units) P.ans P.units = true) {a w}
    (h : Only.Only P.rules (.of P.units) P.units (.goes a dark w)) : ∀ r ∈ ends (sites P.units) a w, ∃ unit why, hole unit (rel a dark) (.name (P.name a)) r why ∈ P.facts := by
  intro r hr
  have nb : isBox dark = false := by simp [isBox]
  obtain ⟨u, h⟩ := of_way closed h (by simp [nb]) (f := fun unit => hole unit (rel a dark) (.name (P.name a)) r (w ++ match P.cause a w with | some w => ": " ++ w | none => ""))
    fun unit => by simp only [ofWay, ite_true]; exact List.mem_map_of_mem hr
  exact ⟨u, _, h⟩

theorem ends_some (T : Sites) (a w : String) : ends T a w ≠ [] := by unfold ends; split <;> simp_all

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
