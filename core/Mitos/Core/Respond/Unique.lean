module

public import Mitos.Core.Respond.Obligation

public section

/-!
# The statements leave no choice

Two correct programs give one snapshot and one request the same result. `Query.Result.Ok` fixes each
order and each status, and the statements of `Mitos.Core.Respond.Obligation` fix what the lists hold.
-/

namespace Mitos.Respond

open Run (Placed)
open Query (Topic Gap Reason Finding Dependencies Body Request Result Response Answer Witness Key.order
  Key.Before look origins fileGaps Increasing)
open Rules (Key Value Scan ids)

/-! ## Lists in one order -/

theorem eq_of_pairwise {α : Type} {R : α → α → Prop} (asymm : ∀ a b, R a b → ¬ R b a)
    {xs ys : List α} (hx : xs.Pairwise R) (hy : ys.Pairwise R) (h : ∀ a, a ∈ xs ↔ a ∈ ys) :
    xs = ys := by
  have nd {l : List α} (hl : l.Pairwise R) : l.Nodup :=
    hl.imp fun {a b} hab (he : a = b) => by subst he; exact asymm a a hab hab
  exact ((List.perm_ext_iff_of_nodup (nd hx) (nd hy)).2 h).eq_of_pairwise
    (fun a b _ _ hab hba => absurd hba (asymm a b hab)) hx hy

theorem eq_of_map_eq {α β : Type} {f : α → β} {xs ys : List α} (h : xs.map f = ys.map f)
    (inj : ∀ x ∈ xs, ∀ y ∈ ys, f x = f y → x = y) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa [eq_comm] using h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [inj x (by simp) y (by simp) h.1, ih h.2 fun a ha b hb =>
        inj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)]

private theorem asymm_of_swap {α : Type} {o : α → α → Ordering}
    (h : ∀ a b, o b a = (o a b).swap) (a b : α) (hab : o a b = .lt) : ¬ o b a = .lt := by
  rw [h a b, hab]; decide

private theorem cmp_swap {α : Type} [Ord α] [Std.OrientedOrd α] (a b : α) :
    compare b a = (compare a b).swap := Std.OrientedOrd.eq_swap

theorem key_asymm (a b : Key) (h : Key.Before a b) : ¬ Key.Before b a :=
  asymm_of_swap (o := Key.order) (fun a b => by
    simp only [Key.order, Ordering.swap_then, ← cmp_swap]) a b h

theorem gap_asymm (a b : Gap) (h : Gap.order a b = .lt) : ¬ Gap.order b a = .lt :=
  asymm_of_swap (fun a b => by simp only [Gap.order, Ordering.swap_then, ← cmp_swap]) a b h

theorem reason_asymm (a b : Reason) (h : Reason.order a b = .lt) : ¬ Reason.order b a = .lt :=
  asymm_of_swap (fun a b => by simp only [Reason.order, Ordering.swap_then, ← cmp_swap]) a b h

theorem lt_asymm' (a b : Nat) (h : a < b) : ¬ b < a := Nat.lt_asymm h

/-! ## Looking up an observation -/

/-- The evidence agrees with the snapshot on these ids. -/
@[expose] def Agree (s : Snapshot) (ev : List Placed) (is : List Nat) : Prop :=
  ∀ i ∈ is, look ev i = look s.placed i

theorem look_eq_some {ps : List Placed} (h : (ids ps).Nodup) {p : Placed} (hp : p ∈ ps) :
    look ps p.id = some p := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome (p := (·.id == p.id)).2 ⟨p, hp, by simp⟩)
  have : q = p := List.inj_on_of_nodup_map h (List.mem_of_find?_eq_some hq) hp
    (by simpa using List.find?_some hq)
  rw [look, hq, this]

theorem placed_nodup {s : Snapshot} (hs : s.Ok) : (ids s.placed).Nodup := by
  simpa [ids, Snapshot.placed_ids hs] using List.nodup_range

theorem agree_of_result {s : Snapshot} (hs : s.Ok) {r : Result} (hr : r.Ok)
    (he : ∀ p ∈ r.evidence, p ∈ s.placed) : Agree s r.evidence r.refs := by
  intro i hi
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hr.2.2.2.1 hi)
  rw [look_eq_some (hr.2.1.imp Nat.ne_of_lt) hp, look_eq_some (placed_nodup hs) (he p hp)]

theorem Agree.mono {s : Snapshot} {ev : List Placed} {is js : List Nat} (h : Agree s ev is)
    (hj : js ⊆ is) : Agree s ev js := fun i hi => h i (hj hi)

theorem filterMap_look {s : Snapshot} {ev : List Placed} {is : List Nat} (h : Agree s ev is)
    {α : Type} (f : Placed → α) :
    (is.filterMap fun i => (look ev i).map f) = is.filterMap fun i => (look s.placed i).map f := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.filterMap_cons, h i List.mem_cons_self,
      ih (h.mono fun _ => List.mem_cons_of_mem i)]

/-! ## One finding -/

/-- What the snapshot fixes of the answers before their status. -/
@[expose] def bare (a : Answer) : Value × List Key := (a.value, a.witnesses.map (·.key))

theorem mem_pairs {as : List Answer} {v : Value} {k : Key} :
    (v, k) ∈ (as.flatMap fun a => a.witnesses.map fun w => (a.value, w.key)) ↔
      ∃ a ∈ as, a.value = v ∧ k ∈ a.witnesses.map (·.key) := by
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, w, hw, rfl, rfl⟩; exact ⟨a, ha, rfl, w, hw, rfl⟩
  · rintro ⟨a, ha, rfl, w, hw, rfl⟩; exact ⟨a, ha, w, hw, rfl, rfl⟩

/-- Two well-formed findings with the same values and supports give them in the same lists. -/
theorem bare_eq {ev ev' : List Placed} {gs gs' : List Gap} {b b' : Bool} {f f' : Finding}
    (h : f.Ok ev gs b) (h' : f'.Ok ev' gs' b')
    (hp : ∀ x, x ∈ (f.answers.flatMap fun a => a.witnesses.map fun w => (a.value, w.key)) ↔
      x ∈ (f'.answers.flatMap fun a => a.witnesses.map fun w => (a.value, w.key))) :
    f.answers.map bare = f'.answers.map bare := by
  have half {ev ev' : List Placed} {gs gs' : List Gap} {b b' : Bool} {f f' : Finding}
      (h : f.Ok ev gs b) (h' : f'.Ok ev' gs' b')
      (hp : ∀ x, x ∈ (f.answers.flatMap fun a => a.witnesses.map fun w => (a.value, w.key)) ↔
        x ∈ (f'.answers.flatMap fun a => a.witnesses.map fun w => (a.value, w.key)))
      {x : Value × List Key} (hx : x ∈ f.answers.map bare) : x ∈ f'.answers.map bare := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hne, -, -, hw, -⟩ := h.2.2.2.1 a ha
    obtain ⟨w, hwm⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨a', ha', hv, -⟩ := mem_pairs.1 ((hp (a.value, w.key)).1
      (mem_pairs.2 ⟨a, ha, rfl, List.mem_map_of_mem hwm⟩))
    refine List.mem_map.2 ⟨a', ha', ?_⟩
    simp only [bare, hv, Prod.mk.injEq, true_and]
    refine eq_of_pairwise key_asymm (h'.2.2.2.1 a' ha').2.2.2.1 hw fun k => ⟨fun hk => ?_, fun hk => ?_⟩
    · obtain ⟨c, hc, hcv, hck⟩ := mem_pairs.1 ((hp (a.value, k)).2 (mem_pairs.2 ⟨a', ha', hv, hk⟩))
      rwa [List.inj_on_of_nodup_map h.2.1 hc ha hcv] at hck
    · obtain ⟨c, hc, hcv, hck⟩ := mem_pairs.1 ((hp (a.value, k)).1 (mem_pairs.2 ⟨a, ha, rfl, hk⟩))
      rwa [List.inj_on_of_nodup_map h'.2.1 hc ha' (hcv.trans hv.symm)] at hck
  have ordered {ev : List Placed} {gs : List Gap} {b : Bool} {f : Finding} (h : f.Ok ev gs b) :
      (f.answers.map bare).Pairwise fun x y => ∃ k ∈ x.2.head?, ∃ l ∈ y.2.head?, Key.Before k l := by
    refine List.pairwise_map.2 ((List.pairwise_filterMap.1 h.2.2.2.2.1).imp_of_mem ?_)
    intro x y hx hy hxy
    obtain ⟨u, us, hu⟩ := List.exists_cons_of_ne_nil (h.2.2.2.1 x hx).1
    obtain ⟨w, ws, hw⟩ := List.exists_cons_of_ne_nil (h.2.2.2.1 y hy).1
    exact ⟨u.key, by simp [bare, hu], w.key, by simp [bare, hw],
      hxy _ (by simp [hu]) _ (by simp [hw])⟩
  refine eq_of_pairwise ?_ (ordered h) (ordered h') fun x =>
    ⟨half h h' hp, half h' h fun x => (hp x).symm⟩
  rintro x y ⟨k, hk, l, hl, hkl⟩ ⟨l', hl', k', hk', hlk⟩
  cases Option.mem_unique hk hk'
  cases Option.mem_unique hl hl'
  exact key_asymm _ _ hkl hlk

open Classical in
/-- The status that `Finding.Ok` leaves for a support with these assumptions. -/
noncomputable def statusOf (f : Finding) (free : Bool) (as : List Assumption) : Status :=
  if f.outcome = .one ∧ f.gaps = [] ∧ f.hasOpen = false ∧ free = true ∧ ∀ a ∈ as, a.isAI = false then
    .confirmed else .inferred

/-- The witness of a key: its assumptions come from the snapshot. -/
noncomputable def full (s : Snapshot) (f : Finding) (free : Bool) (k : Key) : Witness :=
  let as := origins s.placed ⟨k, [], .inferred⟩
  ⟨k, as, statusOf f free as⟩

theorem support_refs {f : Finding} {a : Answer} (ha : a ∈ f.answers) {w : Witness}
    (hw : w ∈ a.witnesses) : w.key.support ⊆ f.refs := fun i hi => by
  simp only [Finding.refs, List.mem_cons, List.mem_append, List.mem_flatMap]
  exact .inl (.inr ⟨a, ha, .inr ⟨w, hw, hi⟩⟩)

theorem answers_eq {s : Snapshot} {ev : List Placed} {gs : List Gap} {b : Bool} {f : Finding}
    (h : f.Ok ev gs b) (ha : Agree s ev f.refs) :
    f.answers = (f.answers.map bare).map fun x => ⟨x.1, x.2.map (full s f b)⟩ := by
  rw [List.map_map]
  refine (List.map_id _).symm.trans (List.map_congr_left fun a hm => ?_)
  obtain ⟨v, ws⟩ := a
  simp only [bare, Function.comp_apply, id_eq, List.map_map, Answer.mk.injEq, true_and]
  refine (List.map_id _).symm.trans (List.map_congr_left fun w hw => ?_)
  obtain ⟨-, -, -, has, hst⟩ := (h.2.2.2.1 _ hm).2.2.2.2 w hw
  have ho : origins s.placed ⟨w.key, [], .inferred⟩ = w.assumes := by
    rw [has, origins, origins, filterMap_look (ha.mono (support_refs hm hw))]
  obtain ⟨k, as, st⟩ := w
  simp only [id_eq, Function.comp_apply, full, ho, Witness.mk.injEq, true_and]
  simp only [statusOf]
  split
  · next hc => exact hst.2 hc
  · next hc => cases st with
    | inferred => rfl
    | confirmed => exact absurd (hst.1 rfl) hc

theorem hasOpen_iff {f : Finding} : f.hasOpen = true ↔
    ∃ r ∈ f.reasons.filter (!·.isRestsOn), r.isUnlinked = true := by
  simp only [Finding.hasOpen, List.any_eq_true, List.mem_filter]
  constructor
  · rintro ⟨r, hr, hu⟩; exact ⟨r, ⟨hr, by cases r <;> first | rfl | cases hu⟩, hu⟩
  · rintro ⟨r, ⟨hr, -⟩, hu⟩; exact ⟨r, hr, hu⟩

/-- Two findings of one topic and subject that hold the same, in evidence that agrees. -/
structure Same (s : Snapshot) (f f' : Finding) : Prop where
  topic   : f.topic = f'.topic
  subject : f.subject = f'.subject
  env     : f.env = f'.env
  outcome : f.outcome = f'.outcome
  bare    : f.answers.map bare = f'.answers.map Respond.bare
  gaps    : f.gaps = f'.gaps
  hasOpen : f.hasOpen = f'.hasOpen
  reasons : ∀ r, r ∈ f.reasons.filter (!·.isRestsOn) ↔ r ∈ f'.reasons.filter (!·.isRestsOn)

theorem same_of_exact {v : View} {s : Snapshot} {gs : List Gap} {S : Scan} {env : Option String}
    {f f' : Finding} {ev ev' : List Placed} {b b' : Bool} (h : f.Ok ev gs b) (h' : f'.Ok ev' gs b')
    (x : FindingExact v s gs S env f) (x' : FindingExact v s gs S env f')
    (ht : f.topic = f'.topic) (hs : f.subject = f'.subject) (he : f.env = f'.env) :
    Same s f f' := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := x'
  rw [← ht, ← hs] at y1 y2 y3
  have hb := bare_eq h h' fun x => (x1 x).trans (y1 x).symm
  have hr := fun r => (x2 r).trans (y2 r).symm
  refine ⟨ht, hs, he, ?_, hb, ?_, ?_, hr⟩
  · rw [h.1, h'.1, ht, ← List.length_map (f := bare), hb, List.length_map]
  · exact eq_of_pairwise lt_asymm' h.2.2.2.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2.2.2.1
      fun n => (x3 n).trans (y3 n).symm
  · rw [Bool.eq_iff_iff, hasOpen_iff, hasOpen_iff]
    exact exists_congr fun r => and_congr_left' (hr r)

theorem Same.eq {s : Snapshot} {f f' : Finding} (m : Same s f f') {ev ev' : List Placed}
    {gs gs' : List Gap} {b : Bool} (h : f.Ok ev gs b) (h' : f'.Ok ev' gs' b)
    (ha : Agree s ev f.refs) (ha' : Agree s ev' f'.refs)
    (hr : f.reasons.filter (·.isRestsOn) = f'.reasons.filter (·.isRestsOn)) : f = f' := by
  have e : full s f b = full s f' b := by
    funext k; simp only [full, statusOf, m.outcome, m.gaps, m.hasOpen]
  have ea : f.answers = f'.answers := by
    rw [answers_eq h ha, answers_eq h' ha', m.bare, e]
  have er : f.reasons = f'.reasons := by
    refine eq_of_pairwise reason_asymm h.2.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2.1 fun r => ?_
    cases hc : r.isRestsOn with
    | true => simpa [hc] using (by rw [hr] :
        r ∈ f.reasons.filter (·.isRestsOn) ↔ r ∈ f'.reasons.filter (·.isRestsOn))
    | false => simpa [hc] using m.reasons r
  cases f; cases f'
  simp only [Finding.mk.injEq]
  exact ⟨m.topic, m.subject, m.env, m.outcome, ea, er, m.gaps⟩

/-! ## Each query -/

theorem Same.settled {s : Snapshot} {f f' : Finding} (m : Same s f f') {ev ev' : List Placed}
    {gs gs' : List Gap} {b b' : Bool} (h : f.Ok ev gs b) (h' : f'.Ok ev' gs' b')
    (ha : Agree s ev f.refs) (ha' : Agree s ev' f'.refs) : f.settled = f'.settled := by
  have hw : (f.witnesses.any fun w => w.assumes.all (!·.isAI)) =
      f'.witnesses.any fun w => w.assumes.all (!·.isAI) := by
    have as {f : Finding} {ev : List Placed} {gs : List Gap} {b : Bool} (h : f.Ok ev gs b)
        (ha : Agree s ev f.refs) : (f.witnesses.any fun w => w.assumes.all (!·.isAI)) =
          (f.answers.map Respond.bare).any fun x => x.2.any fun k =>
            (origins s.placed ⟨k, [], .inferred⟩).all (!·.isAI) := by
      rw [Finding.witnesses, answers_eq h ha]
      simp [List.any_flatMap, List.any_map, Respond.bare, full, Function.comp_def]
    rw [as h ha, as h' ha', m.bare]
  simp only [Finding.settled, m.hasOpen, m.topic, m.outcome, m.gaps, hw]

theorem dependencies_eq {v : View} {s : Snapshot} {req : Request} {gs : List Gap}
    {about lists counts : Placed → Bool} {d d' : Dependencies} {ev ev' : List Placed}
    {ss ss' : List Scope} (h : d.Ok ev gs ss) (h' : d'.Ok ev' gs ss')
    (x : DependsExact v s req gs about lists counts d)
    (x' : DependsExact v s req gs about lists counts d')
    (ha : Agree s ev d.refs) (ha' : Agree s ev' d'.refs) : d = d' := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := x'
  have hf : d.findings = d'.findings := by
    refine eq_of_map_eq (x2.trans y2.symm) fun f hf f' hf' hs => ?_
    obtain ⟨o, t, e, -⟩ := h.2.2 f hf
    obtain ⟨o', t', e', -⟩ := h'.2.2 f' hf'
    have none {f : Finding} {ev : List Placed} (o : f.Ok ev gs true) (t : f.topic = .dependency) :
        f.reasons.filter (·.isRestsOn) = [] := by
      refine List.filter_eq_nil_iff.2 fun r hr hc => ?_
      have := o.2.2.2.2.2.2.2.2.1 r hr
      cases r <;> simp_all [Query.Reason.isRestsOn, Query.Reason.Ok, Query.Topic.restsOn]
    exact (same_of_exact o o' (x3 f hf) (y3 f' hf') (t.trans t'.symm) hs (e.trans e'.symm)).eq o o'
      (ha.mono fun i hi => List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hf, hi⟩))
      (ha'.mono fun i hi => List.mem_append_right _ (List.mem_flatMap.2 ⟨f', hf', hi⟩))
      ((none o t).trans (none o' t').symm)
  cases d; cases d'
  simp only [Dependencies.mk.injEq]
  exact ⟨x1.trans y1.symm, hf, x4.trans y4.symm⟩

theorem findings_eq {v : View} {s : Snapshot} {gs : List Gap} {S : Scan} {env : Option String}
    {ev ev' : List Placed} {ss ss' : List Scope} {repo path repo' path' : String} {b b' i : Nat}
    {fs fs' : List Finding}
    (h : (Query.Trace.site i fs).Ok ev gs ss repo path b env)
    (h' : (Query.Trace.site i fs').Ok ev' gs ss' repo' path' b' env)
    (x : ∀ f ∈ fs, FindingExact v s gs S env f) (x' : ∀ f ∈ fs', FindingExact v s gs S env f)
    (ha : Agree s ev (fs.flatMap Finding.refs)) (ha' : Agree s ev' (fs'.flatMap Finding.refs)) :
    fs = fs' := by
  obtain ⟨-, t, k⟩ := h
  obtain ⟨-, t', k'⟩ := h'
  have same {f f'} (hf : f ∈ fs) (hf' : f' ∈ fs') (ht : f.topic = f'.topic) : Same s f f' :=
    same_of_exact (k f hf).1 (k' f' hf').1 (x f hf) (x' f' hf') ht
      ((k f hf).2.1.trans (k' f' hf').2.1.symm)
      ((k f hf).2.2.1.trans (ht ▸ (k' f' hf').2.2.1.symm))
  have ag {f} (hf : f ∈ fs) : Agree s ev f.refs :=
    ha.mono fun i hi => List.mem_flatMap.2 ⟨f, hf, hi⟩
  have ag' {f} (hf : f ∈ fs') : Agree s ev' f.refs :=
    ha'.mono fun i hi => List.mem_flatMap.2 ⟨f, hf, hi⟩
  have hb : fs.map (fun f => (f.topic, f.outcome, f.settled)) =
      fs'.map fun f => (f.topic, f.outcome, f.settled) := by
    have := t.trans t'.symm
    clear t t'
    refine List.ext_getElem (by simpa using congrArg List.length this) fun n h1 h2 => ?_
    simp only [List.length_map] at h1 h2
    have ht := List.getElem_of_eq this (by simpa using h1)
    rw [List.getElem_map, List.getElem_map] at ht
    have m := same (List.getElem_mem h1) (List.getElem_mem h2) ht
    simp only [List.getElem_map, ht, m.outcome, Prod.mk.injEq, true_and]
    exact m.settled (k _ (List.getElem_mem h1)).1 (k' _ (List.getElem_mem h2)).1
      (ag (List.getElem_mem h1)) (ag' (List.getElem_mem h2))
  have bl {f f' : Finding} (ht : f.topic = f'.topic) : f.blockers fs = f'.blockers fs' := by
    have via (g : Finding) (l : List Finding) : g.blockers l =
        ((l.map fun f => (f.topic, f.outcome, f.settled)).filter fun x =>
          x.1 ∈ g.topic.restsOn && !x.2.2).map fun x => .restsOn x.1 x.2.1 := by
      simp only [Finding.blockers, List.filter_map, List.map_map]
      rfl
    rw [via, via, hb, ht]
  refine eq_of_map_eq (t.trans t'.symm) fun f hf f' hf' ht => ?_
  have o := (k f hf).1
  have o' := (k' f' hf').1
  rw [bl ht] at o
  refine (same hf hf' ht).eq o o' (ag hf) (ag' hf') ?_
  rw [(k f hf).2.2.2.2.2.1, (k' f' hf').2.2.2.2.2.1, bl ht]

/-- Only a file that was read holds an observation. -/
theorem wasRead_of_placed {s : Snapshot} {p : Placed} (h : p ∈ s.placed) :
    wasRead s p.repo p.path = true := by
  obtain ⟨f, hf, hp⟩ := List.mem_flatMap.1 h
  refine List.any_eq_true.2 ⟨f, hf, ?_⟩
  obtain ⟨x, repo, path, o⟩ := f
  unfold Snapshot.File.placed at hp
  split at hp
  · next hx ho =>
    split at hp
    · next ts r ht hr =>
      obtain ⟨e, -, he⟩ := List.mem_filterMap.1 hp
      have hn : r.name = repo := by simpa using List.find?_some hr
      simp only [Snapshot.Entry.place, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at he
      obtain ⟨-, -, -, -, rfl⟩ := he
      simp only at ho
      simp [hn, ho]
    · simp at hp
  · simp at hp

theorem read_of_site {T : Rules.Table} {s : Snapshot} {repo path : String} {b : Nat}
    (h : sitesAt T s repo path b ≠ []) : wasRead s repo path = true := by
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨p, hp, -⟩ := List.mem_map.1 hi
  simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨hp, ⟨⟨-, rfl⟩, rfl⟩, -⟩ := hp
  exact wasRead_of_placed hp

theorem fileGaps_eq {s : Snapshot} {ev : List Placed} {gs : List Gap}
    (h : Agree s ev (gs.flatMap Gap.refs)) (repo path : String) :
    fileGaps ev gs repo path = fileGaps s.placed gs repo path := by
  refine congrArg (List.map _) (List.filter_congr fun g hg => ?_)
  obtain ⟨g, n⟩ := g
  have hg : g ∈ gs := (List.mem_zipIdx' hg).2 ▸ List.getElem_mem _
  cases g with
  | form i => simp [Query.Gap.hides, h i (List.mem_flatMap.2 ⟨_, hg, by simp [Query.Gap.refs]⟩)]
  | _ => rfl

theorem edges_eq {s : Snapshot} {ev ev' : List Placed} {d : Dependencies}
    {es es' : List Query.RepoEdge} (ho : ∀ f ∈ d.findings, f.topic = .dependency)
    (hk : ∀ f ∈ d.findings, ∀ a ∈ f.answers, f.topic.takes a.value = true)
    (hl : d.supports.length = es.length) (hl' : d.supports.length = es'.length)
    (h : ∀ x ∈ d.supports.zip es, x.2.Ok ev x.1.1 x.1.2.1 x.1.2.2)
    (h' : ∀ x ∈ d.supports.zip es', x.2.Ok ev' x.1.1 x.1.2.1 x.1.2.2)
    (ha : Agree s ev d.refs) (ha' : Agree s ev' d.refs) : es = es' := by
  refine List.ext_getElem (hl.symm.trans hl') fun n h1 h2 => ?_
  have hn : n < d.supports.length := hl ▸ h1
  have e := h _ (List.getElem_mem (l := d.supports.zip es) (n := n) (by simp; omega))
  have e' := h' _ (List.getElem_mem (l := d.supports.zip es') (n := n) (by simp; omega))
  simp only [List.getElem_zip] at e e'
  have hm := List.getElem_mem hn
  revert e e' hm
  generalize d.supports[n] = x
  obtain ⟨f, v, w⟩ := x
  intro e e' hm
  simp only [Dependencies.supports, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hm
  obtain ⟨f, hf, a, hal, w, hw, rfl, rfl, rfl⟩ := hm
  have hs : f.refs ⊆ d.refs := fun i hi =>
    List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hf, hi⟩)
  obtain ⟨j, hj⟩ : ∃ j, a.value = .occurrence j := by
    have := hk f hf a hal
    rw [ho f hf] at this
    cases hv : a.value <;> simp_all [Query.Topic.takes]
  have hjr : j ∈ d.refs := hs (by
    simp only [Finding.refs, List.mem_cons, List.mem_append, List.mem_flatMap]
    exact .inl (.inr ⟨a, hal, .inl (by simp [hj, Value.refs])⟩))
  have hsup := (support_refs hal hw).trans hs
  obtain ⟨a1, ⟨p, hp, a2, a3, a4⟩, ⟨i, hi, q, hq, a5⟩, a6⟩ := e
  obtain ⟨b1, ⟨p', hp', b2, b3, b4⟩, ⟨i', hi', q', hq', b5⟩, b6⟩ := e'
  have hsub : f.subject ∈ d.refs := hs (by simp [Finding.refs])
  rw [ha _ hsub] at hp
  rw [ha' _ hsub] at hp'
  cases Option.mem_unique hp hp'
  simp only [hj, Value.refs, List.mem_singleton] at hi hi'
  subst hi hi'
  rw [ha _ hjr] at hq
  rw [ha' _ hjr] at hq'
  cases Option.mem_unique hq hq'
  have hin : w.key.support.tail.dropLast ⊆ d.refs := fun i hi =>
    hsup (List.mem_of_mem_tail (List.dropLast_subset _ hi))
  have hid := Option.some.inj (a3.trans b3.symm)
  rw [filterMap_look (ha.mono hin)] at a6
  rw [filterMap_look (ha'.mono hin)] at b6
  generalize es[n] = x at *
  generalize es'[n] = y at *
  obtain ⟨⟨_, _, _, _⟩, _, _⟩ := x
  obtain ⟨⟨_, _, _, _⟩, _, _⟩ := y
  simp_all

/-! ## The whole result -/

theorem excluded_eq {xs ys : List Query.Excluded} (hx : Increasing Query.Excluded.order xs)
    (hy : Increasing Query.Excluded.order ys) (h : ∀ a, a ∈ xs ↔ a ∈ ys) : xs = ys :=
  eq_of_pairwise (asymm_of_swap fun a b => cmp_swap a.extractor b.extractor) hx hy h

theorem clients_eq {xs ys : List (List Nat)} (hx : Increasing compare xs) (hy : Increasing compare ys)
    (h : ∀ a, a ∈ xs ↔ a ∈ ys) : xs = ys :=
  eq_of_pairwise (asymm_of_swap fun a b => cmp_swap a b) hx hy h

theorem body_eq {v : View} {s : Snapshot} {req : Request} {gs : List Gap} {b b' : Body}
    {ev ev' : List Placed} (x : BodyExact v s req gs b) (x' : BodyExact v s req gs b')
    (k : b.Ok ev gs req) (k' : b'.Ok ev' gs req) (a : Agree s ev b.refs) (a' : Agree s ev' b'.refs)
    (g : Agree s ev (gs.flatMap Gap.refs)) (g' : Agree s ev' (gs.flatMap Gap.refs)) : b = b' := by
  obtain ⟨sn, q, ss⟩ := req
  cases q with
  | trace repo path byte env =>
    cases b with
    | dependencies | graph | imports => exact x.elim
    | trace t =>
    cases b' with
    | dependencies | graph | imports => exact x'.elim
    | trace t' =>
    refine congrArg _ ?_
    simp only [Body.Ok] at k k'
    simp only [BodyExact] at x x'
    have site {i : Nat} {is : List Nat}
        (h : sitesAt (v.table s) s repo path byte = i :: is) : wasRead s repo path = true :=
      read_of_site (h ▸ List.cons_ne_nil _ _)
    have two {is : List Nat} (h : 2 ≤ is.length) : ∃ i j l, is = i :: j :: l := by
      match is, h with
      | i :: j :: l, _ => exact ⟨i, j, l, rfl⟩
    cases t <;> cases t' <;> simp only at x x'
    case noFile.noFile =>
      rw [k.1, k'.1, fileGaps_eq g, fileGaps_eq g',
        excluded_eq k.2.1 k'.2.1 fun y => (x.2 y).trans (x'.2 y).symm]
    case noSite.noSite =>
      rw [k.1, k'.1, fileGaps_eq g, fileGaps_eq g',
        excluded_eq k.2.1 k'.2.1 fun y => (x.2.2.1 y).trans (x'.2.2.1 y).symm,
        clients_eq k.2.2.1 k'.2.2.1 fun y => (x.2.2.2 y).trans (x'.2.2.2 y).symm]
    case choose.choose => rw [← x, ← x']
    case site.site i fs j fs' =>
      obtain rfl : i = j := by simpa using x.1.symm.trans x'.1
      exact congrArg _ (findings_eq k k' x.2 x'.2
        (a.mono fun _ h => List.mem_cons_of_mem _ h) (a'.mono fun _ h => List.mem_cons_of_mem _ h))
    all_goals exfalso
    case noFile.noSite | noSite.noFile => simp_all
    case noFile.site => simp [site x'.1] at x
    case site.noFile => simp [site x.1] at x'
    case noSite.site => simp [x.2.1] at x'
    case site.noSite => simp [x'.2.1] at x
    case noFile.choose => obtain ⟨i, j, l, rfl⟩ := two k'.1; simp [site x'] at x
    case choose.noFile => obtain ⟨i, j, l, rfl⟩ := two k.1; simp [site x] at x'
    case noSite.choose => obtain ⟨i, j, l, rfl⟩ := two k'.1; simp [x.2.1] at x'
    case choose.noSite => obtain ⟨i, j, l, rfl⟩ := two k.1; simp [x'.2.1] at x
    case site.choose => obtain ⟨i, j, l, rfl⟩ := two k'.1; simp [x.1] at x'
    case choose.site => obtain ⟨i, j, l, rfl⟩ := two k.1; simp [x'.1] at x
  | graph =>
    cases b with
    | trace | dependencies | imports => exact x.elim
    | graph d es =>
    cases b' with
    | trace | dependencies | imports => exact x'.elim
    | graph d' es' =>
    have hd : d.refs ⊆ (Body.graph d es).refs := List.subset_append_left _ _
    have hd' : d'.refs ⊆ (Body.graph d' es').refs := List.subset_append_left _ _
    obtain rfl := dependencies_eq k.1 k'.1 x x' (a.mono hd) (a'.mono hd')
    refine congrArg _ (edges_eq (fun f hf => (k.1.2.2 f hf).2.1)
      (fun f hf y hy => ((k.1.2.2 f hf).1.2.2.2.1 y hy).2.1) k.2.2.2.2.1 k'.2.2.2.2.1
      k.2.2.2.2.2 k'.2.2.2.2.2 (a.mono hd) (a'.mono hd'))
  | providers | consumers | explain =>
    cases b with
    | trace | graph | imports => exact x.elim
    | dependencies d =>
    cases b' with
    | trace | graph | imports => exact x'.elim
    | dependencies d' => exact congrArg _ (dependencies_eq k.1 k'.1 x x' a a')
  | impact | path => cases b <;> exact x.elim

/-- All that the statements say of one result, but that its numbers fit. -/
@[expose] def Right (v : View) (s : Snapshot) (req : Request) (r : Result) : Prop :=
  (r.Ok ∧ r.request = req ∧ r.diagnostics = []) ∧ CoverageExact s r ∧ AnswersExact v s req r

instance (v : View) (s : Snapshot) (req : Request) (r : Result) : Decidable (Right v s req r) := by
  unfold Right; infer_instance

theorem Right.unique {v : View} {s : Snapshot} {req : Request} (hs : s.Ok) {r r' : Result}
    (h : Right v s req r) (h' : Right v s req r') : r = r' := by
  obtain ⟨⟨o, q, n⟩, ⟨c1, c2, c3⟩, b, e⟩ := h
  obtain ⟨⟨o', q', n'⟩, ⟨d1, d2, d3⟩, b', e'⟩ := h'
  have hg : r.coverage = r'.coverage := by
    have := eq_of_pairwise gap_asymm o.2.2.2.2.2.1 o'.2.2.2.2.2.1 fun g => (c3 g).trans (d3 g).symm
    generalize r.coverage = x at *
    generalize r'.coverage = y at *
    cases x; cases y; simp_all
  have a := agree_of_result hs o e
  have a' := agree_of_result hs o' e'
  have hb : r.body = r'.body := by
    have k := o.2.2.2.2.2.2.2.2.2.1
    have k' := o'.2.2.2.2.2.2.2.2.2.1
    have ab := a.mono (List.subset_append_left _ _)
    have ab' := a'.mono (List.subset_append_left _ _)
    have ag := a.mono (List.subset_append_right _ _)
    have ag' := a'.mono (List.subset_append_right _ _)
    rw [hg] at b k ag
    rw [q] at k
    rw [q'] at k'
    exact body_eq b b' k k' ab ab' ag ag'
  have hr : r.refs = r'.refs := by rw [Result.refs, Result.refs, hb, hg]
  have hi : ids r.evidence = ids r'.evidence :=
    eq_of_pairwise lt_asymm' o.2.1 o'.2.1 fun i =>
      ⟨fun h => o'.2.2.2.1 (hr ▸ o.2.2.2.2.1 h), fun h => o.2.2.2.1 (hr ▸ o'.2.2.2.2.1 h)⟩
  have hv : r.evidence = r'.evidence := eq_of_map_eq hi fun x hx y hy hxy =>
    List.inj_on_of_nodup_map (placed_nodup hs) (e x hx) (e' y hy) hxy
  cases r; cases r'
  simp_all

/-- Two correct programs give the same result, and refuse the same requests for the same reason. Only
the text of the refusal is left open. -/
theorem Correct.unique {p p' : Programs} (h : Correct p) (h' : Correct p') {v : View} {s : Snapshot}
    (hs : s.Ok) (hv : v.Ok s) {req : Request} :
    (∃ r, p.respond v s req = .result r ∧ p'.respond v s req = .result r) ∨
      ∃ c m m', p.respond v s req = .error ⟨c, m⟩ ∧ p'.respond v s req = .error ⟨c, m'⟩ := by
  obtain ⟨a, b, c⟩ := h .respond_refuses v s req hs hv
  obtain ⟨a', b', c'⟩ := h' .respond_refuses v s req hs hv
  by_cases hq : Takes req
  · by_cases hc : Covered v s
    · obtain ⟨r, hr⟩ := c.1 ⟨hq, hc⟩
      obtain ⟨r', hr'⟩ := c'.1 ⟨hq, hc⟩
      have : r = r' := Right.unique hs
        ⟨h .respond_ok v s req hs hv r hr, h .respond_coverage v s req hs hv r hr,
          h .respond_answers v s req hs hv r hr⟩
        ⟨h' .respond_ok v s req hs hv r' hr', h' .respond_coverage v s req hs hv r' hr',
          h' .respond_answers v s req hs hv r' hr'⟩
      exact .inl ⟨r, hr, this ▸ hr'⟩
    · obtain ⟨m, hm⟩ := b.1 ⟨hq, hc⟩
      obtain ⟨m', hm'⟩ := b'.1 ⟨hq, hc⟩
      exact .inr ⟨_, m, m', hm, hm'⟩
  · obtain ⟨m, hm⟩ := a.1 hq
    obtain ⟨m', hm'⟩ := a'.1 hq
    exact .inr ⟨_, m, m', hm, hm'⟩

end Mitos.Respond
