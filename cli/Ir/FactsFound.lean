module

public import Ir.Facts

public section

/-! # An open place is a hole in the answer, and a link that was found is a link: the proof

`facts_goes` is about each call, `facts_runs` about what code outside of the project can run, `facts_sends`, `facts_serves` and `facts_takes` about the operations of
a protocol, and `facts_gap` about what a reader could not say. Each one starts from what can happen in the program (`Holds`), and uses `found`.
-/

namespace Ir.Program
open Std

/-- A name is in this region, by the groups of these facts. -/
@[expose] def Covers (fs : List Cli.Fact) (r : Mitos.Region) (n : String) : Prop := match r with
  | .any => True
  | .name m => m = n
  | .group g => ∃ ns, .group { name := g, names := some ns } ∈ fs ∧ n ∈ ns

/-- The facts have this link, or a hole where it can be missing. Two things with one name need no link. -/
@[expose] def Told (fs : List Cli.Fact) (rel a b : String) : Prop :=
  (∃ u l, .link u l ∈ fs ∧ l.rel = rel ∧ l.src = a ∧ l.dst = b) ∨ ∃ u h, .hole u h ∈ fs ∧ h.rel = rel ∧ Covers fs h.src a ∧ Covers fs h.dst b

/-- All was read, and the check took the solution. -/
structure Sound (P : Program) (W : World) where
  fit : Fits P.read W
  promise : Promise P.rules W
  whole : ∀ n ∈ P.read.names, (index P.read).has.loaded n = true
  needs : List Name
  checked : check P.rules (index P.read).has P.sol needs = true
  all : ∀ p, P.sol.need p = true → p ∈ needs

theorem told_link {fs u rel a b w} (h : link u rel a b w ∈ fs) : Told fs rel a b := .inl ⟨u, _, h, rfl, rfl, rfl⟩
theorem told_hole {fs u rel src dst w a b} (h : hole u rel src dst w ∈ fs) (ha : Covers fs src a) (hb : Covers fs dst b) : Told fs rel a b := .inr ⟨u, _, h, rfl, ha, hb⟩

theorem mem_once {x : String} {xs} : x ∈ once xs ↔ x ∈ xs := by simp [once]

section
variable {P : Program} {W : World} (G : Sound P W)
include G

theorem unit {u} (h : u ∈ W.units) : u ∈ P.read.units :=
  loaded G.fit G.promise (Checked.of _ _ _ G.checked) G.all h (G.whole _ (G.fit.names u h))
theorem given {x} (h : Holds P.rules W x) : Given P.rules (index P.read).has P.sol x := found G.fit G.promise (Checked.of _ _ _ G.checked) G.all h

omit G in
theorem of_unit {u : Unit} {f} (hu : u ∈ P.read.units) (h : f ∈ ofUnit P (index P.read) u) : f ∈ P.facts :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨u, hu, h⟩)
omit G in
theorem of_step {u : Unit} {s f} (hu : u ∈ P.read.units) (hs : s ∈ u.steps) (h : f ∈ step P (index P.read) u.name s) : f ∈ P.facts :=
  of_unit hu (List.mem_append_right _ (List.mem_flatMap.2 ⟨s, hs, h⟩))

/-- Each call was read, and its facts are there. -/
theorem call {c} (h : W.Has (.call c)) : ∃ u ∈ P.read.units, .call c ∈ u.steps ∧
    ∀ f, (f ∈ goes P (index P.read) u.name c ∨ f ∈ handed P (index P.read) u.name c ∨ f ∈ sends P u.name c ∨ f ∈ serves P u.name c) → f ∈ P.facts := by
  obtain ⟨u, hu, hc⟩ := h
  refine ⟨u, unit G hu, hc, fun f hf => of_step (unit G hu) hc ?_⟩
  simp only [step, List.mem_append]
  rcases hf with h | h | h | h <;> simp [h]

/-! ### The groups -/

theorem by_value {d f} (h : W.Has (.is d (.func f))) : Covers P.facts (.group byValue) (P.shown f) := by
  obtain ⟨u, hu, hs⟩ := h
  refine ⟨_, List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self), mem_once.2 (List.mem_map_of_mem ?_)⟩
  exact List.mem_flatMap.2 ⟨u, unit G hu, List.mem_filterMap.2 ⟨_, hs, rfl⟩⟩
theorem by_hand {d f} (h : W.Has (.is d (.func f))) : Covers P.facts (.group byHand) (P.shown f) := by
  obtain ⟨u, hu, hs⟩ := h
  refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)), mem_once.2 (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ?_)))⟩
  exact List.mem_flatMap.2 ⟨u, unit G hu, List.mem_filterMap.2 ⟨_, hs, rfl⟩⟩
theorem method_by_hand {i} (h : W.Meth i) : Covers P.facts (.group byHand) (P.shown i.fn) := by
  obtain ⟨u, hu, hi⟩ := h
  refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)), mem_once.2 (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨i, ?_, rfl⟩)))⟩
  exact List.mem_flatMap.2 ⟨u, unit G hu, hi⟩
theorem by_name {c p m i} (hc : W.Has (.call c)) (e : c.callee = .method p m) (h : W.Meth i) (w : i.word = m.word) :
    Covers P.facts (.group (byName m.word)) (P.shown i.fn) := by
  obtain ⟨u, hu, hi⟩ := h
  obtain ⟨v, hv, hc⟩ := hc
  refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨m.word, ?_, rfl⟩))))), mem_once.2 (List.mem_append_left _ (List.mem_map.2 ⟨i, ?_, rfl⟩))⟩
  · refine mem_once.2 (List.mem_flatMap.2 ⟨v, unit G hv, List.mem_filterMap.2 ⟨_, hc, ?_⟩⟩)
    obtain ⟨_, _, _, _⟩ := c; cases e; rfl
  · rw [mem_group]; exact ⟨List.mem_flatMap.2 ⟨u, unit G hu, hi⟩, w⟩

/-! ### Calls -/

omit G in
theorem _root_.Ir.Holds.to {T c f} (h : Holds T W (.goes c f)) : W.Has (.call c) ∧ (c.callee = .known f ∨ (∃ p, c.callee = .value p ∧ Holds T W (.can p (.func f))) ∨
    ∃ p m i, c.callee = .method p m ∧ W.Meth i ∧ i.word = m.word ∧ i.fn = f) := by
  cases h with
  | known h e => exact ⟨h, .inl e⟩
  | value h e p => exact ⟨h, .inr (.inl ⟨_, e, p⟩)⟩
  | method h e _ i _ w => exact ⟨h, .inr (.inr ⟨_, _, _, e, i, w, rfl⟩)⟩

/-- **Where a call can go is a link, or the caller has a hole that covers it.** -/
theorem facts_goes {c f} (h : Holds P.rules W (.goes c f)) : P.owner c = P.shown f ∨ Told P.facts "uses" (P.owner c) (P.shown f) := by
  obtain ⟨u, -, -, hf⟩ := call G h.has
  by_cases same : P.owner c = P.shown f
  · exact .inl same
  refine .inr ?_
  by_cases cl : Clear (index P.read).has P.sol c
  · refine told_link (u := u.name) (w := c.site.text) (hf _ (.inl ?_))
    simp only [goes, List.mem_append, List.mem_map, List.mem_filter]
    exact .inl (.inl ⟨f, ⟨given G h cl, by simp [Ne.symm same]⟩, rfl⟩)
  · obtain ⟨hc, e | ⟨p, e, hp⟩ | ⟨p, m, i, e, hi, hw, rfl⟩⟩ := h.to
    · simp [Clear, e] at cl
    · obtain ⟨d, hd⟩ := (origin hp).resolve_left (by simp [Val.words])
      refine told_hole (src := .name (P.owner c)) (dst := if (index P.read).blank p then .any else .group byValue) (u := u.name) (w := s!"{c.site.text} {P.why p}") (hf _ (.inl ?_)) rfl
        (by split; exact trivial; exact by_value G hd)
      simp only [goes, cl, e, ite_false, List.mem_append]; exact .inr List.mem_cons_self
    · refine told_hole (src := .name (P.owner c)) (u := u.name) (w := s!"{c.site.text} {P.why p}") (hf _ (.inl ?_)) rfl (by_name G hc e hi hw)
      simp only [goes, cl, e, ite_false, List.mem_append]; exact .inr List.mem_cons_self

/-! ### Code outside of the project -/

/-- What code outside can get at through what a call hands over. -/
inductive Handed (P : Program) (W : World) (c : Call) : Name → Prop
  | arg {a} : a ∈ P.hands c → Handed P W c a
  | part {p o n x} : Handed P W c p → Holds P.rules W (.can p (.obj o n)) → x ∈ "{*}" :: parts "[*]" n → Handed P W c (o.sub x)
  | back {p F q} : Handed P W c p → Holds P.rules W (.can p (.func F.name)) → W.Fun F → q ∈ F.outs → Handed P W c q
  | made {p t i F q} : Handed P W c p → Holds P.rules W (.can p (.inst t)) → W.Meth i → i.type = t → W.Fun F → F.name = i.fn → q ∈ F.outs → Handed P W c q

/-- A call can run `g` in code outside of the project: it goes there, or nobody knows where, and hands `g` over. -/
structure Runs (P : Program) (W : World) (c : Call) (g : Name) : Prop where
  has : W.Has (.call c)
  out : (∃ f, Holds P.rules W (.goes c f) ∧ (∀ F, W.Fun F → F.name ≠ f) ∧ P.outer.quiet f = false) ∨
    ∃ p, (c.callee = .value p ∨ ∃ m, c.callee = .method p m) ∧ Holds P.rules W (.can p .any)
  gets : ∃ p, Handed P W c p ∧ (Holds P.rules W (.can p (.func g)) ∨ ∃ i, Holds P.rules W (.can p (.inst i.type)) ∧ W.Meth i ∧ i.fn = g)

theorem fn_in {F} (h : W.Fun F) : F ∈ (index P.read).has.fns F.name := by
  obtain ⟨u, hu, hF⟩ := h; exact ((index P.read).has.fns_ok _ _).2 ⟨⟨u, unit G hu, hF⟩, rfl⟩
theorem meth_in {i} (h : W.Meth i) : i ∈ (index P.read).ofType i.type := by
  obtain ⟨u, hu, hi⟩ := h; exact ((index P.read).ofType_ok _ _).2 ⟨⟨u, unit G hu, hi⟩, rfl⟩

theorem is_there {p v} (h : Holds P.rules W (.can p v)) (n : P.sol.need p = true) (o : ¬ Open P.sol p) (w : v.words = false) : v ∈ P.sol.vals p :=
  (itself (given G h n) w).resolve_left o

theorem handed_seen {c} {seen : HashSet Name} (k : closed P (index P.read) (P.hands c) seen = true) (d : dim P seen = none) {p} (h : Handed P W c p) : p ∈ seen := by
  simp only [closed, Bool.and_eq_true, List.all_eq_true, HashSet.contains_iff_mem, HashSet.mem_toList] at k
  simp only [dim, List.find?_eq_none, HashSet.mem_toList, decide_eq_true_eq] at d
  induction h with
  | arg h => exact k.1 _ h
  | part _ hp hx ih =>
    exact (k.2 _ ih).2 _ (List.mem_flatMap.2 ⟨_, is_there G hp (k.2 _ ih).1 (d _ ih) rfl, List.mem_map_of_mem hx⟩)
  | back _ hp hF hq ih =>
    exact (k.2 _ ih).2 _ (List.mem_flatMap.2 ⟨_, is_there G hp (k.2 _ ih).1 (d _ ih) rfl, List.mem_flatMap.2 ⟨_, fn_in G hF, hq⟩⟩)
  | made _ hp hi e hF ef hq ih =>
    subst e
    exact (k.2 _ ih).2 _ (List.mem_flatMap.2 ⟨_, is_there G hp (k.2 _ ih).1 (d _ ih) rfl, List.mem_flatMap.2 ⟨_, meth_in G hi, List.mem_flatMap.2 ⟨_, ef ▸ fn_in G hF, hq⟩⟩⟩)

theorem leaves_of {c g} (h : Runs P W c g) : leaves P (index P.read) c = true := by
  simp only [leaves, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true, Bool.and_eq_true]
  by_cases cl : Clear (index P.read).has P.sol c
  · right
    rcases h.out with ⟨f, hg, no, q⟩ | ⟨p, e, hp⟩
    · refine ⟨f, given G hg cl, List.isEmpty_iff.2 (List.eq_nil_iff_forall_not_mem.2 fun F hF => ?_), by simp [q]⟩
      obtain ⟨⟨u, hu, hF⟩, e⟩ := ((index P.read).has.fns_ok _ _).1 hF
      exact no F ⟨u, G.fit.sub u hu, hF⟩ e
    · exfalso
      rcases e with e | ⟨m, e⟩ <;> simp only [Clear, e] at cl
      · exact cl.2 ((itself (given G hp cl.1) rfl).elim id id)
      · exact cl.1.2 ((itself (given G hp cl.1.1) rfl).elim id id)
  · exact .inl cl

/-- **What code outside can run is a link from the call that handed it over, or the caller has a hole that covers it.** -/
theorem facts_runs {c g} (h : Runs P W c g) : P.owner c = P.shown g ∨ Told P.facts "uses" (P.owner c) (P.shown g) := by
  obtain ⟨u, -, -, hf⟩ := call G h.has
  by_cases same : P.owner c = P.shown g
  · exact .inl same
  refine .inr ?_
  have hl := leaves_of G h
  obtain ⟨p, hp, hg⟩ := h.gets
  have inHand : Covers P.facts (.group byHand) (P.shown g) := by
    rcases hg with hg | ⟨i, -, hi, rfl⟩
    · obtain ⟨d, hd⟩ := (origin hg).resolve_left (by simp [Val.words]); exact by_hand G hd
    · exact method_by_hand G hi
  by_cases k : closed P (index P.read) (P.hands c) (reach P (index P.read) (P.hands c) ∅) = true
  · cases d : dim P (reach P (index P.read) (P.hands c) ∅) with
    | none =>
      have hs := handed_seen G k d hp
      have kn := k; have dn := d
      simp only [closed, Bool.and_eq_true, List.all_eq_true, HashSet.contains_iff_mem, HashSet.mem_toList] at kn
      simp only [dim, List.find?_eq_none, HashSet.mem_toList, decide_eq_true_eq] at dn
      refine told_link (u := u.name) (w := c.site.text) (hf _ (.inr (.inl ?_)))
      · simp only [handed, hl, ite_true, List.mem_append, List.mem_map]
        refine .inl ⟨P.shown g, mem_once.2 (List.mem_filter.2 ⟨List.mem_map_of_mem ?_, by simp [Ne.symm same]⟩), rfl⟩
        refine List.mem_flatMap.2 ⟨p, HashSet.mem_toList.2 hs, List.mem_flatMap.2 ?_⟩
        rcases hg with hg | ⟨i, hg, hi, rfl⟩
        · exact ⟨_, is_there G hg (kn.2 _ hs).1 (dn _ hs) rfl, by simp⟩
        · exact ⟨_, is_there G hg (kn.2 _ hs).1 (dn _ hs) rfl, List.mem_map_of_mem (meth_in G hi)⟩
    | some q =>
      refine told_hole (src := .name (P.owner c)) (u := u.name) (w := s!"{c.site.text} gives code outside of the project a value: {P.why q}") (hf _ (.inr (.inl ?_))) rfl inHand
      · simp [handed, hl, k, d, hole]
  · refine told_hole (src := .name (P.owner c)) (dst := .any) (u := u.name) (w := s!"{c.site.text} gives code outside of the project more than can be followed") (hf _ (.inr (.inl ?_))) rfl trivial
    · simp [handed, hl, k, hole]

/-! ### Protocols -/

/-- **An operation that a call can send is a link, or its function has a hole to each operation.** -/
theorem facts_sends {c op} (h : Holds P.rules W (.sends c op)) : Told P.facts "sends" (P.owner c) op := by
  have hc : W.Has (.call c) := by cases h; assumption
  obtain ⟨u, -, -, hf⟩ := call G hc
  obtain ⟨r, hr, st, a, ha, hv⟩ := given G h
  have inside (f) (hh : f ∈ (texts P.sol a).map (fun op => link u.name "sends" (P.owner c) op c.site.text) ++
      if P.sol.need a && decide (¬ Open P.sol a) && decide (Exact P.sol a) then [] else [hole u.name "sends" (.name (P.owner c)) .any s!"{c.site.text} sends an operation that is not known: {P.why a}"]) : f ∈ P.facts := by
    refine hf _ (.inr (.inr (.inl (List.mem_flatMap.2 ⟨r, List.mem_filter.2 ⟨hr, by simp [says, st]⟩, ?_⟩))))
    simp only [ha]; exact hh
  by_cases k : (P.sol.need a && decide (¬ Open P.sol a) && decide (Exact P.sol a)) = true
  · have k' := k
    simp only [Bool.and_eq_true, decide_eq_true_eq] at k'
    exact told_link (inside _ (List.mem_append_left _ (List.mem_map.2 ⟨op, exactly (hv k'.1.1) k'.1.2 k'.2, rfl⟩)))
  · exact told_hole (src := .name (P.owner c)) (dst := .any) (inside _ (List.mem_append_right _ (by rw [ite_eq_right k]; exact List.mem_singleton.2 rfl))) rfl trivial

/-- **So is one that a table serves.** -/
theorem facts_serves {c r op f} (h : Holds P.rules W (.serves r c op f)) : Told P.facts "serves" (P.shown f) op := by
  obtain ⟨u, -, -, hf⟩ := call G h.hasCall
  obtain ⟨hr, st, hv⟩ := given G h
  have inside (x) (hh : x ∈ (rows P.sol r c).map (fun (op, h) => link u.name "serves" (P.shown h) op c.site.text) ++
      if P.sol.loose then [hole u.name "serves" (.group byValue) .any s!"{c.site.text} serves operations that are not known"] else []) : x ∈ P.facts :=
    hf _ (.inr (.inr (.inr (List.mem_append_left _ (List.mem_flatMap.2 ⟨r, List.mem_filter.2 ⟨hr, by simp [says, st]⟩, hh⟩)))))
  rcases hv with l | hv
  · obtain ⟨d, hd⟩ := h.mentioned
    exact told_hole (src := .group byValue) (dst := .any) (inside _ (List.mem_append_right _ (by rw [ite_eq_left l]; exact List.mem_singleton.2 rfl))) (by_value G hd) trivial
  · exact told_link (inside _ (List.mem_append_left _ (List.mem_map.2 ⟨_, hv, rfl⟩)))

/-- **And one that a call serves with one function.** -/
theorem facts_takes {c op f} (h : Holds P.rules W (.takes c op f)) : Told P.facts "serves" (P.shown f) op := by
  have hc : W.Has (.call c) := by cases h; assumption
  have ⟨d, hd⟩ : ∃ d, W.Has (.is d (.func f)) := by cases h with | one _ _ _ _ _ _ h => exact (origin h).resolve_left (by simp [Val.words])
  obtain ⟨u, -, -, hf⟩ := call G hc
  obtain ⟨r, hr, st, a, b, ha, hb, hv, hw⟩ := given G h
  have inside (x) (hh : x ∈ (texts P.sol a).flatMap (fun op => (funcs P.sol b).map fun h => link u.name "serves" (P.shown h) op c.site.text) ++
        if P.sol.need a && P.sol.need b && decide (¬ Open P.sol a) && decide (¬ Open P.sol b) && decide (Exact P.sol a) then []
        else [hole u.name "serves" (.group byValue) .any s!"{c.site.text} serves an operation or has a handler that is not known"]) : x ∈ P.facts := by
    refine hf _ (.inr (.inr (.inr (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, List.mem_filter.2 ⟨hr, by simp [says, st]⟩, ?_⟩)))))
    simp only [ha, hb]; exact hh
  by_cases k : (P.sol.need a && P.sol.need b && decide (¬ Open P.sol a) && decide (¬ Open P.sol b) && decide (Exact P.sol a)) = true
  · have k' := k
    simp only [Bool.and_eq_true, decide_eq_true_eq] at k'
    obtain ⟨⟨⟨⟨na, nb⟩, oa⟩, ob⟩, x⟩ := k'
    exact told_link (inside _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨op, exactly (hv na) oa x, List.mem_map.2 ⟨f, (hw nb).resolve_left ob, rfl⟩⟩)))
  · exact told_hole (src := .group byValue) (dst := .any) (inside _ (List.mem_append_right _ (by rw [ite_eq_right k]; exact List.mem_singleton.2 rfl))) (by_value G hd) trivial

/-! ### What a reader could not say -/

/-- **A gap of a reader is a hole in each relation, from where it is to all that it can lead to.** -/
theorem facts_gap {u g rel} (hu : u ∈ W.units) (hg : g ∈ u.gaps) (hr : rel ∈ P.rels) {F} (hF : F ∈ u.fns) (at' : g.src.text = "" ∨ F.name = g.src) {H} (hH : W.Fun H)
    (to : g.dst = [] ∨ ∃ n ∈ g.dst, n = H.name ∨ n.text = "" ∧ (n.word ≠ "" ∧ n.word = H.name.word ∨ n.word = "" ∧ n.unit = H.name.unit)) :
    Told P.facts rel (P.shown F.name) (P.shown H.name) := by
  have hu := unit G hu
  have ⟨r, hr', c⟩ : ∃ r ∈ (if g.dst = [] then [Mitos.Region.any] else g.dst.map P.end'), Covers P.facts r (P.shown H.name) := by
    rcases to with e | ⟨n, hn, e⟩
    · exact ⟨.any, by simp [e], trivial⟩
    refine ⟨P.end' n, by rw [ite_eq_right (List.ne_nil_of_mem hn)]; exact List.mem_map_of_mem hn, ?_⟩
    obtain ⟨v, hv, hH⟩ := hH
    have hv' := unit G hv
    unfold end'
    by_cases t : n.text = ""
    · simp only [t, ne_eq, not_true_eq_false, ite_false]
      by_cases w : n.word = ""
      · simp only [w, not_true_eq_false, ite_false]
        split
        · rename_i k
          obtain ⟨x, hx, k⟩ := List.any_eq_true.1 k
          have k : x.name = n.unit := by simpa using k
          have : v.name = n.unit := by
            rw [G.promise.fn v hv H hH]
            rcases e with e | ⟨-, e | e⟩
            · exact e ▸ rfl
            · exact absurd w e.1
            · exact e.2.symm
          rw [← this]
          exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨v, hv', rfl⟩))), mem_once.2 (List.mem_append_left _ (List.mem_map.2 ⟨H, hH, rfl⟩))⟩
        · trivial
      · simp only [w, not_false_eq_true, ite_true]
        have hw : n.word = H.name.word := by rcases e with e | ⟨-, e | e⟩; exact e ▸ rfl; exact e.2; exact absurd e.1 w
        refine ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨n.word, mem_once.2 ?_, rfl⟩) |> List.mem_append_left _, mem_once.2 (List.mem_append_left _ (List.mem_map.2 ⟨H, ?_, rfl⟩))⟩
        · exact List.mem_flatMap.2 ⟨u, hu, List.mem_flatMap.2 ⟨g, hg, List.mem_filterMap.2 ⟨n, hn, by simp [t, w]⟩⟩⟩
        · rw [mem_group]; exact ⟨List.mem_flatMap.2 ⟨v, hv', hH⟩, hw.symm⟩
    · simp only [ne_eq, t, not_false_eq_true, ite_true]
      rcases e with rfl | e
      · rfl
      · exact absurd e.1 t
  refine told_hole (of_unit hu (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, List.mem_flatMap.2 ⟨rel, hr, List.mem_map.2 ⟨r, hr', rfl⟩⟩⟩)))) ?_ c
  by_cases e : g.src.text = ""
  · simp only [e, ite_true]
    exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨u, hu, rfl⟩))), mem_once.2 (List.mem_append_left _ (List.mem_map.2 ⟨F, hF, rfl⟩))⟩
  · simp only [e, ite_false]; exact congrArg P.shown (at'.resolve_left e).symm

end

/-- info: 'Ir.Program.facts_goes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_goes
/-- info: 'Ir.Program.facts_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_runs

end Ir.Program
