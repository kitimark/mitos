module

public import Ir.Check

public section

/-! # Nothing is missing: the proof -/

namespace Ir

set_option linter.unusedSectionVars false

/-- The units that were read are some of the whole program, and the index of names and words is right. -/
structure Fits (R : Read) (W : World) : Prop where
  sub : ∀ u ∈ R.units, u ∈ W.units
  once : ∀ u ∈ W.units, ∀ v ∈ W.units, u.name = v.name → u = v
  names : ∀ u ∈ W.units, u.name ∈ R.names
  having : ∀ u ∈ W.units, ∀ w, W.words u.name w → u.name ∈ R.having w

/-- Values come only from a step that says so. -/
theorem origin {T W x} (h : Holds T W x) : match x with | .can _ v => (v = .any ∨ v.words = true) ∨ ∃ d, W.Has (.is d v) | _ => True := by
  induction h with
  | is h => exact .inr ⟨_, h⟩
  | copy _ _ ih => exact ih
  | load _ _ _ _ _ ih => exact ih
  | arg _ _ _ _ _ _ ih => exact ih
  | ret _ _ _ _ _ _ ih => exact ih
  | pass _ _ _ _ _ _ _ ih => exact ih
  | store _ _ _ _ ih => exact ih
  | join _ _ _ _ _ => exact .inl (.inr (Val.words_join _ _))
  | _ => first | trivial | exact .inl (.inl rfl)

theorem Holds.has {T W c f} (h : Holds T W (.goes c f)) : W.Has (.call c) := by cases h <;> assumption
theorem Holds.how {T W c f} (h : Holds T W (.goes c f)) : W.Has (.call c) ∧ (c.callee = .known f ∨ (∃ p, c.callee = .value p ∧ Holds T W (.can p (.func f))) ∨
    ∃ i, W.Meth i ∧ f = i.fn) := by
  cases h with
  | known h e => exact ⟨h, .inl e⟩
  | value h e p => exact ⟨h, .inr (.inl ⟨_, e, p⟩)⟩
  | method h e _ i _ _ => exact ⟨h, .inr (.inr ⟨_, i, rfl⟩)⟩
theorem Holds.hasCall {T W r c op f} (h : Holds T W (.serves r c op f)) : W.Has (.call c) := by cases h; assumption
theorem Holds.mentioned {T W r c op f} (h : Holds T W (.serves r c op f)) : ∃ d, W.Has (.is d (.func f)) := by
  cases h with | serves _ _ _ _ _ _ _ _ _ h => exact (origin h).resolve_left (by simp [Val.words])

variable {T : Protocol} {W : World} {R : Read} {B : Tables R} {S : Sol} {needs : List Name}

/-- What an answer has to have for `x`. -/
@[expose] def Given (T : Protocol) {R : Read} (B : Tables R) (S : Sol) : Fact → Prop
  | .can p v => S.need p = true → Open S p ∨ ∃ u ∈ S.vals p, u.Covers v
  | .goes c f => Clear B S c → f ∈ targets B S c
  | .serves r c op h => r ∈ T.serves ∧ c.callee.static = some r.callee ∧ (S.loose = true ∨ (op, h) ∈ rows S r c)
  | .takes c op h => ∃ r ∈ T.ones, c.callee.static = some r.callee ∧ ∃ a b, c.args[r.op]? = some a ∧ c.args[r.handler]? = some b ∧
      (S.need a = true → Open S a ∨ ∃ u ∈ S.vals a, u.Covers (.text op)) ∧ (S.need b = true → Open S b ∨ h ∈ funcs S b)
  | .sends c op => ∃ r ∈ T.sends, c.callee.static = some r.callee ∧ ∃ a, c.args[r.op]? = some a ∧ (S.need a = true → Open S a ∨ ∃ u ∈ S.vals a, u.Covers (.text op))

theorem mem_texts {p s} : s ∈ texts S p ↔ .text s ∈ S.vals p := by
  simp only [texts, List.mem_filterMap]; constructor
  · rintro ⟨v, h, e⟩; cases v <;> simp at e; subst e; exact h
  · exact fun h => ⟨_, h, rfl⟩
theorem mem_funcs {p s} : s ∈ funcs S p ↔ .func s ∈ S.vals p := by
  simp only [funcs, List.mem_filterMap]; constructor
  · rintro ⟨v, h, e⟩; cases v <;> simp at e; subst e; exact h
  · exact fun h => ⟨_, h, rfl⟩
theorem mem_objs {p o n} : (o, n) ∈ objs S p ↔ .obj o n ∈ S.vals p := by
  simp only [objs, List.mem_filterMap]; constructor
  · rintro ⟨v, h, e⟩; cases v <;> simp at e; obtain ⟨rfl, rfl⟩ := e; exact h
  · exact fun h => ⟨_, h, rfl⟩

theorem Into.cov {a q v} (h : Into S a q) (ha : S.need a = true → Open S a ∨ ∃ u ∈ S.vals a, u.Covers v) : Open S q ∨ ∃ u ∈ S.vals q, u.Covers v := by
  rcases h with h | ⟨h, i⟩
  · exact .inl h
  · exact (ha h).imp (i _) fun ⟨u, hu, c⟩ => ⟨u, i _ hu, c⟩

/-- A place that is not open has each function, object and type itself. -/
theorem itself {p v} (h : Open S p ∨ ∃ u ∈ S.vals p, u.Covers v) (n : v.words = false) : Open S p ∨ v ∈ S.vals p :=
  h.imp_right fun ⟨_, hu, c⟩ => c.eq n ▸ hu
theorem exactly {p s} (h : Open S p ∨ ∃ u ∈ S.vals p, u.Covers (.text s)) (o : ¬ Open S p) (e : Exact S p) : s ∈ texts S p := by
  obtain ⟨u, hu, c⟩ := h.resolve_left o
  have w : u.words = true := by rcases c with rfl | c; rfl; exact c.1
  obtain ⟨t, ht, rfl⟩ := e u hu w
  exact c.text ▸ ht
/-- What is known of a part of a text, also if nothing is. -/
theorem lang_of {p v} (h : Open S p ∨ ∃ u ∈ S.vals p, u.Covers v) : ∃ u ∈ S.vals p, ∀ s, Lang v.pieces s → Lang u.pieces s := by
  rcases h with h | ⟨u, hu, c⟩
  · exact ⟨_, h, fun s _ => Val.lang_any s⟩
  · exact ⟨u, hu, fun _ => c.lang⟩

section
variable (fit : Fits R W) (pr : Promise T W) (k : Checked T B S needs) (all : ∀ p, S.need p = true → p ∈ needs)
include fit pr k all

theorem loaded {u} (hu : u ∈ W.units) (h : B.loaded u.name = true) : u ∈ R.units := by
  obtain ⟨v, hv, e⟩ := (B.loaded_ok _).1 h
  exact fit.once _ (fit.sub _ hv) _ hu e ▸ hv

/-- A unit that can write a place that the question needs was read, or the place is open anyway. -/
theorem near {u p} (hu : u ∈ W.units) (hp : S.need p = true) (m : May W u p) : Open S p ∨ u ∈ R.units := by
  rcases k.ready with r | r
  · exact .inr (loaded fit pr k all hu (r _ (fit.names _ hu)))
  refine (r p (all p hp)).imp_right fun r => loaded fit pr k all hu ?_
  rcases m with e | ⟨n, w⟩
  · rw [e]; exact r.1 ((B.known_ok _).2 (e ▸ fit.names _ hu))
  · exact r.2 n _ (fit.having _ hu _ w)

theorem ruled {c r} (h : W.Has (.call c)) (hr : r ∈ T.words) (s : c.callee.static = some r.1) : ∃ u ∈ R.units, .call c ∈ u.steps := by
  obtain ⟨u, hu, hc⟩ := h
  exact ⟨u, loaded fit pr k all hu (k.words _ hr _ (fit.having _ hu _ (pr.rule _ hu _ hc _ hr s))), hc⟩

theorem fnIn {F q} (h : W.Fun F) (hq : q ∈ F.params) (n : S.need q = true) : Open S q ∨ F ∈ B.fns F.name := by
  obtain ⟨u, hu, hF⟩ := h
  have e := pr.params F ⟨u, hu, hF⟩ q hq
  exact (near fit pr k all hu n (.inl ((pr.fn _ hu _ hF).trans e.1.symm))).imp_right fun hl => (B.fns_ok _ _).2 ⟨⟨u, hl, hF⟩, rfl⟩

/-- The mention of `f` as a value was read, if a parameter of `f` is needed. -/
theorem mention {d F q} (h : W.Has (.is d (.func F.name))) (hF : W.Fun F) (hq : q ∈ F.params) (n : S.need q = true) :
    Open S q ∨ ∃ u ∈ R.units, .is d (.func F.name) ∈ u.steps := by
  obtain ⟨u, hu, hs⟩ := h
  have e := pr.params F hF q hq
  have m : May W u q := by have := pr.taken _ hu _ _ hs; unfold May at this ⊢; rw [e.1, e.2]; exact this
  exact (near fit pr k all hu n m).imp_right fun hl => ⟨u, hl, hs⟩

theorem loose {d F q} (h : W.Has (.is d (.func F.name))) (hF : W.Fun F) (hq : q ∈ F.params.drop (if kept T d && !S.loose then 1 else 0))
    (n : S.need q = true) : Open S q := by
  have hq' := List.mem_of_mem_drop hq
  rcases mention fit pr k all h hF hq' n with h | ⟨u, hu, hs⟩
  · exact h
  rcases fnIn fit pr k all hF hq' n with h | hB
  · exact h
  have := (k.steps u hu _ hs).2
  simp only at this
  split at this <;> rename_i c <;> simp only [c] at hq <;> exact this F hB q (by simpa using hq) n

theorem hit {o : Name} {f : String} : Hit f (o.sub f) = true := by simp [Hit, Name.sub]

/-- **What can happen in the whole program is in the answer.** Most of the program may be unread. -/
theorem found {x} (h : Holds T W x) : Given T B S x := by
  induction h with
  | @is d v h =>
    intro n
    obtain ⟨u, hu, hs⟩ := h
    rcases near fit pr k all hu n (pr.is _ hu _ _ hs) with h | hl
    · exact .inl h
    · exact ((k.steps u hl _ hs).1 n).imp_right fun h => ⟨_, h, .inl rfl⟩
  | @copy d s v h _ ih =>
    intro n
    obtain ⟨u, hu, hs⟩ := h
    rcases near fit pr k all hu n (pr.copy _ hu _ _ hs) with h | hl
    · exact .inl h
    · exact (k.steps u hl _ hs n).cov ih
  | @load d p f o n x v h _ hx _ i1 i2 =>
    intro m
    obtain ⟨u, hu, hs⟩ := h
    rcases near fit pr k all hu m (pr.load _ hu _ _ _ hs) with h | hl
    · exact .inl h
    rcases k.steps u hl _ hs m with h | ⟨⟨np, op⟩, h⟩
    · exact .inl h
    exact (h (o, n) (mem_objs.2 ((itself (i1 np) rfl).resolve_left op)) x hx).cov i2
  | @dark d p f h _ ih =>
    intro m
    obtain ⟨u, hu, hs⟩ := h
    rcases near fit pr k all hu m (pr.load _ hu _ _ _ hs) with h | hl
    · exact .inl h
    rcases k.steps u hl _ hs m with h | ⟨⟨np, op⟩, -⟩
    · exact .inl h
    · exact absurd ((itself (ih np) rfl).elim id id) op
  | @join d a b v w h _ _ i1 i2 =>
    intro m
    obtain ⟨u, hu, hs⟩ := h
    rcases near fit pr k all hu m (pr.join _ hu _ _ _ hs) with h | hl
    · exact .inl h
    rcases k.steps u hl _ hs m with h | ⟨⟨na, nb⟩, h⟩
    · exact .inl h
    obtain ⟨x, hx, lx⟩ := lang_of (i1 na)
    obtain ⟨y, hy, ly⟩ := lang_of (i2 nb)
    exact .inr ⟨_, h x hx y hy, .inr ⟨Val.words_join _ _, Val.words_join _ _, fun s l => by
      obtain ⟨p, q, hp, hq, e⟩ := Val.lang_join.1 l
      exact Val.lang_join.2 ⟨p, q, lx p hp, ly q hq, e⟩⟩⟩
  | @unknown d w h =>
    intro m
    obtain ⟨u, hu, hs⟩ := h
    exact .inl ((near fit pr k all hu m (pr.dark _ hu _ _ hs)).elim id fun hl => k.steps u hl _ hs m)
  | @store p f s o n v h _ _ i1 i2 =>
    intro m
    obtain ⟨u, hu, hs⟩ := h
    rcases k.storing with h | h
    · exact absurd (h ▸ all _ m) (by simp)
    · have hl := h _ (fit.having _ hu _ (pr.store _ hu _ _ _ hs))
      rcases k.stores u (loaded fit pr k all hu hl) _ hs with ⟨⟨np, op⟩, h⟩ | h
      · exact (h (o, n) (mem_objs.2 ((itself (i1 np) rfl).resolve_left op)) m).cov i2
      · exact .inl (h _ (all _ m) (hit fit pr k all))
  | known _ e => intro _; simp [targets, e]
  | @value c p f _ e _ ih =>
    intro cl
    simp only [Clear, e] at cl
    have := (itself (ih cl.1) rfl).resolve_left cl.2
    simp only [targets, e, List.mem_filterMap]
    exact ⟨_, this, rfl⟩
  | @method c p m t i _ e _ hi et ew ih =>
    intro cl
    simp only [Clear, e] at cl
    have hv := (itself (ih cl.1.1) rfl).resolve_left cl.1.2
    have := cl.2 _ hv
    simp only [Val.inst?, Option.all_some] at this
    obtain ⟨u, hu, d, hs⟩ := (B.insts_ok t).1 this
    have hi' := pr.impls _ (fit.sub _ hu) _ _ hs _ hi et
    simp only [targets, e, List.mem_flatMap]
    exact ⟨_, hv, List.mem_map.2 ⟨i, (B.impls_ok _ _).2 ⟨⟨u, hu, hi'⟩, by rw [et, ew]⟩, rfl⟩⟩
  | @arg c f F a q v g hF e z _ ig ih =>
    intro n
    have hq := (List.of_mem_zip z).2
    subst e
    obtain ⟨hc, e | ⟨p, e, hp⟩ | ⟨i, hi, e⟩⟩ := g.how
    · obtain ⟨u, hu, hs⟩ := hc
      have e' := pr.params F hF q hq
      have m : May W u q := by have := pr.known _ hu _ _ hs e; unfold May at this ⊢; rw [e'.1, e'.2]; exact this
      rcases near fit pr k all hu n m with h | hl
      · exact .inl h
      rcases fnIn fit pr k all hF hq n with h | hB
      · exact .inl h
      have := (k.steps u hl _ hs).2.1
      simp only [ArgsOk, e] at this
      exact (this F hB _ z n).cov ih
    · have : ∃ d, W.Has (.is d (.func F.name)) ∧ kept T d = false := Classical.byContradiction fun no =>
        pr.kept _ _ _ hc e hp fun d hd => by
          cases hk : kept T d
          · exact absurd ⟨d, hd, hk⟩ no
          · rfl
      obtain ⟨d, hd, hk⟩ := this
      exact .inl (loose fit pr k all hd hF (by simpa [hk] using hq) n)
    · rcases fnIn fit pr k all hF hq n with h | hB
      · exact .inl h
      · obtain ⟨⟨u, hu, hi'⟩, -⟩ := (B.fns_ok _ _).1 hB
        exact .inl (k.method u hu F hi' (pr.method _ hi F hF e) q hq n)
  | @ret c f F o r v g hF e z _ ig ih =>
    intro n
    have ho := (List.of_mem_zip z).1
    obtain ⟨u, hu, hs⟩ := g.has
    rcases near fit pr k all hu n (pr.outs _ hu _ hs _ ho) with h | hl
    · exact .inl h
    rcases (k.steps u hl _ hs).1 o ho n with h | ⟨cl, h⟩
    · exact .inl h
    obtain ⟨hl', -, h⟩ := h f (ig cl)
    obtain ⟨w, hw, hF'⟩ := hF
    have hw' := loaded fit pr k all hw (by rw [pr.fn _ hw _ hF', e]; exact hl')
    exact (h F ((B.fns_ok _ _).2 ⟨⟨w, hw', hF'⟩, e⟩) _ z rfl).cov ih
  | @ext c f o g nf ho ig =>
    intro n
    obtain ⟨u, hu, hs⟩ := g.has
    rcases near fit pr k all hu n (pr.outs _ hu _ hs _ ho) with h | hl
    · exact .inl h
    rcases (k.steps u hl _ hs).1 o ho n with h | ⟨cl, h⟩
    · exact .inl h
    obtain ⟨-, ne, -⟩ := h f (ig cl)
    obtain ⟨F, hF⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨⟨w, hw, hF⟩, e⟩ := (B.fns_ok _ _).1 hF
    exact absurd e (nf F ⟨w, fit.sub _ hw, hF⟩)
  | @lost c p o h e _ ho ih =>
    intro n
    obtain ⟨u, hu, hs⟩ := h
    rcases near fit pr k all hu n (pr.outs _ hu _ hs _ ho) with h | hl
    · exact .inl h
    rcases (k.steps u hl _ hs).1 o ho n with h | ⟨cl, -⟩
    · exact .inl h
    · rcases e with e | ⟨m, e⟩ <;> simp only [Clear, e] at cl
      · exact absurd ((itself (ih cl.1) rfl).elim id id) cl.2
      · exact absurd ((itself (ih cl.1.1) rfl).elim id id) cl.1.2
  | @taken d f F q h kd hF e hq =>
    intro n; subst e
    exact .inl (loose fit pr k all h hF (by simpa [kd] using hq) n)
  | @anyone F q hF m hq =>
    intro n
    rcases fnIn fit pr k all hF hq n with h | hB
    · exact .inl h
    · obtain ⟨⟨u, hu, hi⟩, -⟩ := (B.fns_ok _ _).1 hB
      exact .inl (k.method u hu F hi m q hq n)
  | @sends c r a op h hr s ha _ ih =>
    exact ⟨r, hr, s, a, ha, ih⟩
  | @serves c r a o n s l kk i m h hc hr st ha _ _ _ hi _ _ i1 i2 i3 i4 i5 =>
    refine ⟨hr, st, ?_⟩
    obtain ⟨u, hu, hs⟩ := ruled fit pr k all hc (r := (r.callee, r.word)) (by simp only [Protocol.words, List.mem_append, List.mem_map]; exact .inl (.inr ⟨r, hr, rfl⟩)) st
    rcases (k.steps u hu _ hs).2.2 r hr st with h | ⟨w, -⟩
    · exact .inl h
    · right
      obtain ⟨no, na, w⟩ := w a (by simp [ha])
      have h1 := mem_objs.2 ((itself (i1 na) rfl).resolve_left no)
      obtain ⟨⟨n2, o2, x2⟩, ⟨n3, o3⟩, w⟩ := w _ h1
      have h2 := exactly (i2 n2) o2 x2
      have h3 := mem_objs.2 ((itself (i3 n3) rfl).resolve_left o3)
      have hr' := List.mem_range.2 hi
      obtain ⟨⟨n4, o4, x4⟩, ⟨n5, o5⟩⟩ := w _ h3 i hr'
      have h4 := exactly (i4 n4) o4 x4
      have h5 := mem_funcs.2 ((itself (i5 n5) rfl).resolve_left o5)
      simp only [rows, ha, List.mem_flatMap, List.mem_map]
      exact ⟨(o, n), h1, s, h2, (l, kk), h3, i, hr', m, h4, h, h5, rfl⟩
  | @one c r a b op h hc hr st ha hb _ _ i1 i2 =>
    exact ⟨r, hr, st, a, b, ha, hb, i1, fun n => (itself (i2 n) rfl).imp_right mem_funcs.2⟩
  | @pass c r a op h F q v hs ha hF e hq _ is ih =>
    intro n
    have hq' := List.mem_of_getElem? hq
    subst e
    obtain ⟨hr, st, is⟩ := is
    obtain ⟨d, hd⟩ := hs.mentioned
    by_cases l : S.loose = true
    · exact .inl (loose fit pr k all hd hF (by simpa [l] using hq') n)
    · have is := is.resolve_left l
      obtain ⟨u, hu, hc⟩ := ruled fit pr k all hs.hasCall (r := (r.callee, r.word)) (by simp only [Protocol.words, List.mem_append, List.mem_map]; exact .inl (.inr ⟨r, hr, rfl⟩)) st
      obtain ⟨-, w⟩ := ((k.steps u hu _ hc).2.2 r hr st).resolve_left l
      rcases fnIn fit pr k all hF hq' n with h | hB
      · exact .inl h
      exact (w _ is F hB q (by simp [hq]) n a (by simp [ha])).cov ih
  | @rest r c op h F q hs hF e hq _ =>
    intro n; subst e
    obtain ⟨d, hd⟩ := hs.mentioned
    exact .inl (loose fit pr k all hd hF (by split; exact hq; exact List.mem_of_mem_drop (i := 1) (by simpa using hq)) n)
end

/-- info: 'Ir.found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms found

end Ir
