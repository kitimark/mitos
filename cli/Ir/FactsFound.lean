module

public import Ir.Facts
meta import Ir.Facts
meta import Ir.Fits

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

theorem Kept.after {fs a b c unit at'} (l : link unit "keeps" a b at' ∈ fs) (h : Kept fs b c) : Kept fs a c := by
  induction h with
  | here => exact .more .here l
  | more _ m ih => exact .more ih m

variable {P : Program}

/-- What the facts have of the few ways. -/
theorem of_few {a b} (t : P.thin = true) (h : (a, b) ∈ P.few) : ∃ unit, link unit "keeps" (boxName a) (boxName b) "" ∈ P.facts := by
  refine ⟨P.home, List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ ?_)))⟩
  rw [ite_eq_left t]; exact List.mem_map.2 ⟨(a, b), h, rfl⟩

theorem of_mixed {a b w} (t : P.thin = true) (g : (a, b, w) ∈ P.ans.goes) (ba : isBox a = true) (bb : isBox b = true) (n : (isLib a && isLib b) = false) :
    link P.home "keeps" (P.name a) (P.name b) "" ∈ P.facts := by
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
  rw [ite_eq_left t]
  refine List.mem_map.2 ⟨(P.name a, P.name b), ?_, rfl⟩
  exact HashSet.mem_toList.2 (HashSet.mem_ofList.2 (List.contains_iff_mem.2 (List.mem_filterMap.2 ⟨(a, b, w), HashSet.mem_toList.2 g, by simp [ba, bb, n]⟩)))

/-- Each way between two boxes is there, by the order. -/
theorem of_thin (t : P.thin = true) : ∀ n a c, P.rank a = n → (a, c) ∈ P.boxed → Kept P.facts (boxName a) (boxName c) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a c hn h
    have t' := t
    simp only [thin, List.all_eq_true] at t'
    have hx := t' (a, c) h
    simp only [Bool.or_eq_true, beq_iff_eq, HashSet.contains_ofList, List.contains_iff_mem] at hx
    rcases hx with (rfl | hx) | hx
    · exact .here
    · obtain ⟨u, l⟩ := of_few t hx; exact .more .here l
    · split at hx
      · rename_i b _
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hx
        obtain ⟨⟨h1, h2⟩, h3⟩ := hx
        obtain ⟨u, l⟩ := of_few t h1
        exact .after l (ih _ (hn ▸ h3) b c rfl h2)
      · cases hx

/-- What the answer has is in the facts, but for what stands apart. -/
theorem of_goes {a b w} (g : (a, b, w) ∈ P.ans.goes)
    (k : (P.thin && isBox a && isBox b) = false) (o : P.through a b w = false) {f : String → Cli.Fact} (hf : ∀ unit, f unit ∈ ofWay P P.near (sites P.units) unit a b w) : ∃ unit, f unit ∈ P.facts := by
  refine ⟨P.unitOf P.homes a, List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨(a, b, w), HashSet.mem_toList.2 g, ?_⟩)))⟩
  simp only [k, o, Bool.false_eq_true, ite_false]
  exact List.mem_append_left _ (hf _)

theorem of_way (closed : Only.closed P.rules (.of P.units) P.ans P.units = true) {a b w} (h : Only.Only P.rules (.of P.units) P.units (.goes a b w))
    (k : (P.thin && isBox a && isBox b) = false) (o : P.through a b w = false) {f : String → Cli.Fact} (hf : ∀ unit, f unit ∈ ofWay P P.near (sites P.units) unit a b w) : ∃ unit, f unit ∈ P.facts :=
  of_goes (HashSet.contains_iff_mem.1 (Only.only_found _ _ closed h)) k o hf

/-- **Each way that can happen is a link, or some links from one box to the next.** Two functions with one name are one thing. So a walk over these facts comes to all that a
walk over the program comes to. A way through a parameter is the one thing that stands apart (`through`): it is only for a question that starts there, and `facts_through` says what
is left of it. The relation is `rel`, or `can-be` for a method that only code outside can have put there. -/
theorem facts_way (closed : Only.closed P.rules (.of P.units) P.ans P.units = true) {a b w}
    (h : Only.Only P.rules (.of P.units) P.units (.goes a b w)) (d : b ≠ dark) :
    P.name a = P.name b ∨ P.through a b w = true ∨ (∃ unit at', link unit (how P.rels a b w) (P.name a) (P.name b) at' ∈ P.facts) ∨ (isBox a = true ∧ isBox b = true ∧ Kept P.facts (P.name a) (P.name b)) := by
  by_cases e : P.name a = P.name b
  · exact .inl e
  cases o : P.through a b w with | true => exact .inr (.inl rfl) | false => ?_
  refine .inr (.inr ?_)
  cases k : (P.thin && isBox a && isBox b) with
  | false =>
    obtain ⟨u, h⟩ := of_way closed h k o (f := fun unit => link unit (how P.rels a b w) (P.name a) (P.name b) (P.place a b)) fun unit => by simp [ofWay, d, e]
    exact .inl ⟨u, _, h⟩
  | true =>
    simp only [Bool.and_eq_true] at k
    obtain ⟨⟨t, ba⟩, bb⟩ := k
    refine .inr ⟨ba, bb, ?_⟩
    have hg := HashSet.contains_iff_mem.1 (Only.only_found _ _ closed h)
    cases n : isLib a && isLib b with
    | false => exact .more .here (of_mixed t hg ba bb n)
    | true =>
      simp only [Bool.and_eq_true] at n
      have := of_thin t _ (P.rep a) (P.rep b) rfl (List.mem_filterMap.2 ⟨(a, b, w), HashSet.mem_toList.2 hg, by simp [n.1, n.2]⟩)
      simpa [name, ba, bb, n.1, n.2] using this

/-- **A way through a parameter is not lost.** A question that starts at the function has it, and somebody else leads to the same thing in its own right, for each question. Which of the
callers hands over what is the work of `Ir/Handed.lean`. Tests check that, and no proof. -/
theorem facts_through (closed : Only.closed P.rules (.of P.units) P.ans P.units = true) {a b w}
    (h : Only.Only P.rules (.of P.units) P.units (.goes a b w)) (o : P.through a b w = true) :
    (isBox a = true ∨ P.name a = P.name b ∨ ∃ unit at', link unit "takes" (P.name a) (P.name b) at' ∈ P.facts) ∧
    ∃ c, c ≠ a ∧ (P.name c = P.name b ∨ ∃ unit rel at', rel ≠ "takes" ∧ link unit rel (P.name c) (P.name b) at' ∈ P.facts) := by
  have t : ∀ a b w, how P.rels a b w ≠ "takes" ∧ rel a b ≠ "takes" := by
    intro a b w; constructor
    · unfold how rel; split <;> (try split) <;> simp
    · unfold rel; split <;> simp
  constructor
  · by_cases ba : isBox a = true
    · exact .inl ba
    by_cases e : P.name a = P.name b
    · exact .inr (.inl e)
    refine .inr (.inr ⟨P.unitOf P.homes a, P.place a b, List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2
      ⟨(a, b, w), HashSet.mem_toList.2 (HashSet.contains_iff_mem.1 (Only.only_found _ _ closed h)), ?_⟩)))⟩)
    simp [ba, o, handed, e]
  · unfold through at o
    simp only [Bool.and_eq_true] at o
    obtain ⟨⟨⟨_, d⟩, _⟩, o⟩ := o
    split at o
    · rename_i c _
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true'] at o
      refine ⟨c, o.1, ?_⟩
      by_cases e : P.name c = P.name b
      · exact .inl e
      rcases o.2 with own | ⟨⟨g, n⟩, k⟩
      · obtain ⟨at', hat⟩ : ∃ at', ((c, b), at') ∈ P.own.toList := by
          have hm := HashMap.mem_iff_contains.2 own
          exact ⟨P.own[(c, b)], HashMap.mem_toList_iff_getElem?_eq_some.2 (HashMap.getElem?_eq_some_getElem hm)⟩
        exact .inr ⟨P.unitOf P.homes c, rel c b, at', (t c b "").2, List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hat, by simp [e]⟩))⟩
      · have db : b ≠ dark := by simpa using d
        obtain ⟨u, l⟩ := of_goes (HashSet.contains_iff_mem.1 g) (by rw [Bool.and_assoc, k, Bool.and_false]) (by simp [through, n])
          (f := fun unit => link unit (how P.rels c b "") (P.name c) (P.name b) (P.place c b)) fun unit => by simp [ofWay, db, e]
        exact .inr ⟨u, _, _, (t c b "").1, l⟩
    · cases o

/-- **And one to something that is not known is a hole** from there. Where that is the call of a method, the hole leads to what has its name. Where only few functions can be there
(`near`), each of them is a link in place of the hole. -/
theorem facts_open (closed : Only.closed P.rules (.of P.units) P.ans P.units = true) {a w}
    (h : Only.Only P.rules (.of P.units) P.units (.goes a dark w)) : ∀ r ∈ ends (sites P.units) a w,
      (∃ unit why, hole unit (rel a dark) (.name (P.name a)) r why ∈ P.facts) ∨
      ∃ fs, nearOf P.near r = some fs ∧ ∀ f ∈ fs, ∃ unit at', link unit (how P.rels a f lent) (P.name a) (P.name f) at' ∈ P.facts := by
  intro r hr
  have nb : isBox dark = false := by decide
  cases n : nearOf P.near r with
  | none =>
    obtain ⟨u, h⟩ := of_way closed h (by simp [nb]) (by simp [through]) (f := fun unit => hole unit (rel a dark) (.name (P.name a)) r (P.says a w))
      fun unit => by simp only [ofWay, ite_true]; exact List.mem_flatMap.2 ⟨r, hr, by simp [n]⟩
    exact .inl ⟨u, _, h⟩
  | some fs =>
    by_cases t : P.unbuilt a w = true
    · obtain ⟨u, h⟩ := of_way closed h (by simp [nb]) (by simp [through]) (f := fun unit => hole unit (rel a dark) (.name (P.name a)) r (P.says a w))
        fun unit => by simp only [ofWay, ite_true]; exact List.mem_flatMap.2 ⟨r, hr, by simp [n, t]⟩
      exact .inl ⟨u, _, h⟩
    refine .inr ⟨fs, rfl, fun f hf => ?_⟩
    obtain ⟨u, h⟩ := of_way closed h (by simp [nb]) (by simp [through]) (f := fun unit => link unit (how P.rels a f lent) (P.name a) (P.name f) (P.place a f))
      fun unit => by simp only [ofWay, ite_true]; exact List.mem_flatMap.2 ⟨r, hr, by simp only [n, t]; exact List.mem_map.2 ⟨f, hf, rfl⟩⟩
    exact ⟨u, _, h⟩

/-- A way to something that is not known always has an end, so it is never without a hole or a link. -/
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
    refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨n.word, w t' k, rfl⟩)))), mem_once.2 (List.mem_append_left _ (List.mem_map.2 ⟨F, ?_, rfl⟩))⟩
    rw [mem_group]; exact ⟨List.mem_flatMap.2 ⟨u, hu, hF⟩, e.symm⟩
  · simp only [k, not_true_eq_false, ite_false]
    split
    · rw [e, ← own]
      exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨u, hu, rfl⟩))))), mem_once.2 (List.mem_append_left _ (List.mem_map.2 ⟨F, hF, rfl⟩))⟩
    · trivial

theorem by_src {n : Name} {u : Unit} {F : Fn} (hu : u ∈ P.units) (hF : F ∈ u.fns) (e : n.text = "" ∨ n = F.name) : Covers P.facts (P.src' u n) (P.shown F.name.text) := by
  unfold src'
  by_cases t : n.text = ""
  · simp only [t, ite_true]
    exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨u, hu, rfl⟩))))), mem_once.2 (List.mem_append_left _ (List.mem_map.2 ⟨F, hF, rfl⟩))⟩
  · simp only [t, ite_false]; rw [e.resolve_left t]; rfl

theorem of_unit {u : Unit} {f} (hu : u ∈ P.units) (h : f ∈ P.ofUnit u) : f ∈ P.facts := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨u, hu, h⟩)))

theorem by_set {n : Name} {u : Unit} {s ns m} (hu : u ∈ P.units) (e : n = .ofSet s) (hs : (s, ns) ∈ u.sets) (hm : m ∈ ns) (r : Mitos.Region) :
    Covers P.facts (side ((whole u).map (·.1)) u n r) (P.shown m.text) := by
  subst e
  simp only [side, Name.isSet, Name.ofSet, beq_self_eq_true, Bool.and_self, ite_true]
  by_cases c : ((whole u).map (·.1)).contains s = true
  · simp only [c, ite_true]
    have all : whole u = u.sets := by
      by_cases k : (u.sets.all fun s => s.2.all (·.text != "")) = true
      · simp only [whole, k, ite_true]
      · simp only [whole, k] at c; simp at c
    have f : set (inSet u.name s) (ns.map (P.shown ·.text)) ∈ P.sets u := List.mem_map.2 ⟨(s, ns), by rw [all]; exact hs, rfl⟩
    exact ⟨_, of_unit hu (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ f))), mem_once.2 (List.mem_map.2 ⟨m, hm, rfl⟩)⟩
  · simp only [c]; trivial

/-- **A gap of a reader is a hole in each relation, from where it is to each function that it can lead to.** Each side can be a set of its unit. -/
theorem facts_gap {u v g rel F H} (hu : u ∈ P.units) (hg : g ∈ u.gaps) (hr : rel ∈ P.rels) (hF : F ∈ u.fns)
    (at' : g.src.isSet = false ∧ (g.src.text = "" ∨ g.src = F.name) ∨ ∃ s ns, g.src = .ofSet s ∧ (s, ns) ∈ u.sets ∧ F.name ∈ ns)
    (hv : v ∈ P.units) (hH : H ∈ v.fns) (own : v.name = H.name.unit) (t : H.name.text ≠ "")
    (to : g.dst = [] ∨ ∃ n ∈ g.dst, (n.isSet = false ∧ (n = H.name ∨ n.text = "" ∧ (n.word ≠ "" ∧ n.word = H.name.word ∨ n.word = "" ∧ n.unit = H.name.unit))) ∨
      ∃ s ns, n = .ofSet s ∧ (s, ns) ∈ u.sets ∧ H.name ∈ ns) :
    Told P.facts rel (P.shown F.name.text) (P.shown H.name.text) := by
  let names := (whole u).map (·.1)
  have ⟨r, hr', c⟩ : ∃ r ∈ (if g.dst = [] then [Mitos.Region.any] else g.dst.map fun n => side names u n (P.end' n)), Covers P.facts r (P.shown H.name.text) := by
    rcases to with e | ⟨n, hn, e⟩
    · exact ⟨.any, by simp [e], trivial⟩
    refine ⟨side names u n (P.end' n), by rw [ite_eq_right (List.ne_nil_of_mem hn)]; exact List.mem_map_of_mem hn, ?_⟩
    rcases e with ⟨no, e⟩ | ⟨s, ns, e, hs, hm⟩
    · simp only [side, no, Bool.false_eq_true, ite_false]
      refine by_end hv hH own e t fun t' w' => ?_
      exact mem_once.2 (List.mem_flatMap.2 ⟨u, hu, List.mem_filterMap.2 ⟨n, List.mem_append_left _ (List.mem_flatMap.2 ⟨g, hg, hn⟩), by simp [t', w']⟩⟩)
    · exact by_set hu e hs hm _
  have s' : Covers P.facts (side names u g.src (P.src' u g.src)) (P.shown F.name.text) := by
    rcases at' with ⟨no, e⟩ | ⟨s, ns, e, hs, hm⟩
    · simp only [side, no, Bool.false_eq_true, ite_false]; exact by_src hu hF e
    · exact by_set hu e hs hm _
  refine told_hole (of_unit hu (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, List.mem_flatMap.2 ⟨rel, hr, List.mem_map.2 ⟨r, hr', rfl⟩⟩⟩))))) s' c

/-- **A name that the compiler does not resolve is a hole to each function with this word.** -/
theorem facts_written {u v r rel F H} (hu : u ∈ P.units) (hg : r ∈ u.refs) (hr : P.refs r.how = some rel) (hF : F ∈ u.fns) (at' : r.src.text = "" ∨ r.src = F.name)
    (hv : v ∈ P.units) (hH : H ∈ v.fns) (own : v.name = H.name.unit) (t : H.name.text ≠ "") (e : r.dst.text = "") (w : r.dst.word ≠ "") (same : r.dst.word = H.name.word) :
    Told P.facts rel (P.shown F.name.text) (P.shown H.name.text) := by
  refine told_hole (of_unit hu (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hg, by rw [ref, ite_eq_left e]; rw [hr]; exact List.mem_singleton.2 rfl⟩))))) (by_src hu hF at') ?_
  refine by_end hv hH own (.inr ⟨e, .inl ⟨w, same⟩⟩) t fun _ _ => ?_
  exact mem_once.2 (List.mem_flatMap.2 ⟨u, hu, List.mem_filterMap.2 ⟨r.dst, List.mem_append_right _ (List.mem_map_of_mem hg), by simp [e, w]⟩⟩)

/-- info: 'Ir.Program.facts_way' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_way
/-- info: 'Ir.Program.facts_through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_through
/-- info: 'Ir.Program.facts_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_gap
/-- info: 'Ir.Program.facts_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_written

/-! ### The functions by what is said of them -/

private meta def someSizes : HashMap String (List Program.Shape) := .ofList [("a", ["2", "1", "(int)(bool)"]), ("b", ["1"]), ("c", ["1", "(?)(bool)"]), ("d", ["(int)()"])]
-- `Fitters.get` is the same as to ask `fitting` of each one.
#guard ["(int)(bool)", "(?)(bool)", "(int)()", "1", "2", "3", "(string)(bool)", "?"].all fun n => (Program.Fitters.of someSizes ["a", "b", "x", "c", "d", "a"]).get n == ["a", "b", "x", "c", "d", "a"].filter (Program.fitting someSizes n)

end Ir.Program
