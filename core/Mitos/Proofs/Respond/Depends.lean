module

public import Mitos.Proofs.Respond.Finding

@[expose] public section

/-! The dependency queries: the findings, the providers and the edges. -/

namespace Mitos.Proofs.Respond

open Mitos.Impl.Respond
open Mitos.Impl.Rules (Held index lookup lookup_eq)
open Mitos.Query (Topic Gap Reason Finding Witness Answer look Dependencies)
open Mitos.Respond (View at_ Agree Gives question FindingExact DependsExact declares providersOf seen
  look_eq_some placed_nodup)
open Mitos.Rules (Table Scan Value Derivation ids derivations)
open Run (Placed)

section
variable {v : View} {s : Snapshot} {S : Scan} {G : List Gap} {t : Topic} {env : Option String}
  {p : Placed} {x : Said}

/-! ## What the rules say -/

/-- What `findings` asks about each topic. -/
def ask (T : Table) (S : Scan) (hs : List (Nat × List Held)) (t : Topic) (env : Option String)
    (p : Placed) : Said :=
  match question t env with
  | some q => if S.placed.any (·.id == p.id) then (asking T hs q).said (known S []) p else {}
  | none => {}

theorem Seen.within (h : Seen v s S G) (hp : p ∈ s.placed) :
    S.placed.any (·.id == p.id) = true ↔ p ∈ S.placed := by
  constructor
  · intro ha
    by_contra hn
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 (List.any_eq_true.1 ha))
    rw [show S.placed.find? _ = none from h.look hp hn] at hy
    cases hy
  · exact fun hm => List.any_eq_true.2 ⟨p, hm, by simp⟩

theorem ask_says {scopes : Option (List Scope)} (h : Seen v s (seen s scopes) G) (hp : p ∈ s.placed) :
    Says v s (seen s scopes) G t env p
      (ask (v.table s) (seen s scopes) (held s (seen s scopes) G) t env p) := by
  have none' : ∀ {S : Scan}, (∀ {α : Type} (f : Rules.Question → Placed → List α),
      at_ S t env p.id f = []) → Says v s S G t env p {} := fun hn =>
    ⟨(hn _).symm, (hn _).symm, (hn _).symm, by simp [hn]⟩
  unfold ask
  cases hq : question t env with
  | none => exact none' fun f => by simp [at_, hq]
  | some q =>
    dsimp only
    split
    · next hm =>
      have hl := look_eq_some h.scan ((h.within hp).1 hm)
      have e {α : Type} (f : Rules.Question → Placed → List α) :
          at_ (seen s scopes) t env p.id f = f q p := Mitos.Respond.at_eq hq hl f
      exact ⟨by rw [e, said_derivations], by rw [e, said_stops], by rw [e, said_unlinked],
        by rw [e, said_gaps h.gaps]⟩
    · next hm =>
      exact none' fun f => by simp [at_, h.look hp fun hc => hm ((h.within hp).2 hc)]

/-- Each derivation is a support of the finding. -/
theorem answer_of (h : Seen v s S G) (hp : p ∈ s.placed) (hx : Says v s S G t env p x)
    {fs : List Finding} (hm : p ∈ S.placed) {d : Derivation} (hd : Gives (v.table s) S t env p d) :
    ∃ a ∈ (made s fs t env p x).answers, a.value = d.value ∧ ∃ w ∈ a.witnesses, w.key = d.key := by
  obtain ⟨g, hg, hd⟩ := (hx.mem_groups h hp).2 ((hx.gives h hp).2 ⟨hm, hd⟩)
  exact ⟨_, mem_made.2 ⟨g, hg, rfl⟩, (groups_value hg hd).symm, _, List.mem_map_of_mem hd, rfl⟩

/-- Each support of the finding is a derivation. -/
theorem of_answer (h : Seen v s S G) (hp : p ∈ s.placed) (hx : Says v s S G t env p x)
    {fs : List Finding} {a : Answer} (ha : a ∈ (made s fs t env p x).answers) {w : Witness}
    (hw : w ∈ a.witnesses) : p ∈ S.placed ∧
      ∃ d, Gives (v.table s) S t env p d ∧ d.value = a.value ∧ d.key = w.key := by
  obtain ⟨g, hg, rfl⟩ := mem_made.1 ha
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hw
  obtain ⟨hm, hx⟩ := (hx.gives h hp).1 ((hx.mem_groups h hp).1 ⟨g, hg, hd⟩)
  exact ⟨hm, d, hx, groups_value hg hd, rfl⟩

theorem has_witness {fs : List Finding} {a : Answer} (ha : a ∈ (made s fs t env p x).answers) :
    ∃ w, w ∈ a.witnesses := by
  obtain ⟨g, hg, rfl⟩ := mem_made.1 ha
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ ((groups_spec x).whole g hg).2
  exact ⟨_, List.mem_map_of_mem hd⟩

end

/-! ## Providers -/

/-- The last observation of a chain is one that the last step takes. -/
theorem extend_last {ps : List Placed} {steps : List Rules.Step} {c d : List Placed}
    (h : d ∈ Rules.extend ps steps c) (hn : steps ≠ []) :
    ∃ st ∈ steps.getLast?, ∃ p ∈ d.getLast?, ∃ c', st.takes c' p = true := by
  induction steps generalizing c with
  | nil => exact absurd rfl hn
  | cons st rest ih =>
    simp only [Rules.extend, List.mem_flatMap, List.mem_filter] at h
    obtain ⟨p, ⟨-, ht⟩, h⟩ := h
    cases rest with
    | nil =>
      simp only [Rules.extend, List.mem_singleton] at h
      subst h
      exact ⟨st, rfl, p, by simp, c, ht⟩
    | cons st' rest => simpa [List.getLast?_cons_cons] using ih h (by simp)

theorem declares_of {T : Table} {ps : List Placed} {p : Placed} {d : Derivation}
    (hd : d ∈ derivations T ps .dependency p) {q : Placed} (hq : q ∈ d.chain.getLast?) :
    declares T q = true := by
  obtain ⟨-, hr, hc⟩ := Rules.mem_derivations.1 hd
  have : ∃ st ∈ d.rule.steps.getLast?, ∃ c, st.takes c q = true := by
    cases hs : d.rule.steps with
    | nil => simp [hs, Rules.chainsAt] at hc
    | cons st rest =>
      simp only [hs, Rules.chainsAt] at hc
      split at hc
      · next ht =>
        cases rest with
        | nil =>
          simp only [Rules.extend, List.mem_singleton] at hc
          rw [hc] at hq
          cases hq
          exact ⟨st, rfl, [], ht⟩
        | cons st' rest =>
          obtain ⟨st'', h1, p', h2, c, h3⟩ := extend_last hc (by simp)
          cases Option.mem_unique hq h2
          exact ⟨st'', by simpa [List.getLast?_cons_cons] using h1, c, h3⟩
      · cases hc
  obtain ⟨st, h1, c, h2⟩ := this
  simp only [Rules.Step.takes, Bool.and_eq_true] at h2
  simp only [declares, Bool.and_eq_true, List.any_eq_true]
  exact ⟨h2.1.1.1.1, d.rule, hr, by rw [Option.mem_def.1 h1]; exact h2.1.1.1.2⟩

section
variable {v : View} {s : Snapshot} {G : List Gap} {p : Placed}

/-- A dependency is answered with a declaration of the scan. -/
theorem provider_of (h : Seen v s s.scan G) (hp : p ∈ s.placed) {d : Derivation}
    (hd : d ∈ derivations (v.table s) s.placed .dependency p) :
    ∃ q ∈ s.placed, d.value = .occurrence q.id ∧ declares (v.table s) q = true := by
  obtain ⟨hq, hr, hc⟩ := Rules.mem_derivations.1 hd
  obtain ⟨c, he, -⟩ := Rules.chainsAt_head hc
  have hne : d.chain ≠ [] := by simp [he]
  refine ⟨d.chain.getLast hne, Rules.chain_mem hp hd _ (List.getLast_mem hne), ?_,
    declares_of hd (List.getLast?_eq_getLast_of_ne_nil hne)⟩
  have := h.view.table.dependency_value d.rule hr
  simp [Derivation.value, this, Rules.lastOccurrence, ids, List.getLastD_eq_getLast?,
    List.getLast?_eq_getLast_of_ne_nil hne]

/-! ## The findings -/

/-- One finding of a dependency query. -/
abbrev dep (v : View) (s : Snapshot) (G : List Gap) (p : Placed) : Finding :=
  made s [] .dependency none p (ask (v.table s) s.scan (held s s.scan G) .dependency none p)

theorem dep_eq (ts : List (List String)) (hp : p ∈ s.placed) : finish [] (draft [] none p.id .dependency
    ((asking (v.table s) (held s s.scan G) .dependency).said (known s.scan ts) p)) = dep v s G p := by
  rw [said_wanted]
  have : s.scan.placed.any (·.id == p.id) = true := List.any_eq_true.2 ⟨p, hp, by simp⟩
  simp only [dep, made, ask, question, this, ite_true]
  rfl

/-- What `depends` gives, in the terms of the statements. -/
theorem depends_eq (req : Query.Request) (about : Placed → Bool)
    (lists counts : Placed → List Nat → Bool) :
    depends (v.table s) s.scan (held s s.scan G) req.scopes about lists counts =
      { providers := ids (s.placed.filter fun p => declares (v.table s) p && about p)
        findings := ((s.placed.filter fun p => (v.table s).asks .dependency p &&
          req.scopes.contains p.scope).filter fun p => lists p (providersOf (v.table s) s p)).map
            (dep v s G)
        unlisted := (s.placed.filter fun p => (v.table s).asks .dependency p &&
          req.scopes.contains p.scope).countP fun p => counts p (providersOf (v.table s) s p) } := by
  have hpr (ts) (p : Placed) : ((asking (v.table s) (held s s.scan G) .dependency).asked.derivations
      (known s.scan ts) p).flatMap (·.value.refs) = providersOf (v.table s) s p := by
    rw [asked_derivations]; rfl
  simp only [depends, hpr, Dependencies.mk.injEq]
  refine ⟨rfl, List.map_congr_left fun p hp => ?_, rfl⟩
  exact dep_eq _ (List.mem_filter.1 (List.mem_filter.1 hp).1).1

variable {req : Query.Request} {about lists counts : Placed → Bool} {d : Dependencies}

/-- A dependency query as the statements describe it, with the findings that `finish` makes. -/
structure Depends (v : View) (s : Snapshot) (G : List Gap) (req : Query.Request)
    (about lists counts : Placed → Bool) (d : Dependencies) : Prop where
  providers : d.providers = ids (s.placed.filter fun p => declares (v.table s) p && about p)
  findings  : d.findings = ((s.placed.filter fun p => (v.table s).asks .dependency p &&
    req.scopes.contains p.scope).filter lists).map (dep v s G)
  unlisted  : d.unlisted = (s.placed.filter fun p => (v.table s).asks .dependency p &&
    req.scopes.contains p.scope).countP fun p => counts p && (providersOf (v.table s) s p).isEmpty

theorem depends_right (req : Query.Request) (about lists counts : Placed → Bool)
    {l c : Placed → List Nat → Bool} (hl : ∀ p, l p (providersOf (v.table s) s p) = lists p)
    (hc : ∀ p, c p (providersOf (v.table s) s p) =
      (counts p && (providersOf (v.table s) s p).isEmpty)) :
    Depends v s G req about lists counts
      (depends (v.table s) s.scan (held s s.scan G) req.scopes about l c) := by
  rw [depends_eq]
  exact ⟨rfl, by simp only [hl], by simp only [hc]⟩

theorem Depends.exact (hd : Depends v s G req about lists counts d) (h : Seen v s s.scan G) :
    DependsExact v s req G about lists counts d := by
  refine ⟨hd.providers, ?_, fun f hf => ?_, hd.unlisted⟩
  · rw [hd.findings, List.map_map]; rfl
  · rw [hd.findings] at hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
    have hp := (List.mem_filter.1 (List.mem_filter.1 hp).1).1
    exact made_exact h hp (ask_says (scopes := none) h hp) .nil

/-- The reference that a finding is about. -/
theorem Depends.mem (hd : Depends v s G req about lists counts d) {f : Finding} :
    f ∈ d.findings ↔ ∃ p ∈ s.placed, (v.table s).asks .dependency p = true ∧
      p.scope ∈ req.scopes ∧ lists p = true ∧ f = dep v s G p := by
  rw [hd.findings]
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem, and_assoc]
  exact exists_congr fun p => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => eq_comm

theorem ids_increasing (hs : s.Ok) (k : Placed → Bool) :
    (ids (s.placed.filter k)).Pairwise (· < ·) := by
  refine List.Pairwise.sublist (List.filter_sublist.map _) ?_
  rw [Snapshot.placed_ids hs]; exact List.pairwise_lt_range

theorem Depends.refs (hd : Depends v s G req about lists counts d) (h : Seen v s s.scan G) :
    d.refs ⊆ ids s.placed := by
  intro i hi
  rcases List.mem_append.1 hi with hi | hi
  · rw [hd.providers] at hi; exact (List.filter_sublist.map _).subset hi
  · obtain ⟨f, hf, hi⟩ := List.mem_flatMap.1 hi
    obtain ⟨p, hp, -, -, -, rfl⟩ := hd.mem.1 hf
    exact made_refs h hp (ask_says (scopes := none) h hp) .nil hi

/-- Nothing that a dependency query follows is an unsupported form. -/
theorem Depends.premises (hd : Depends v s G req about lists counts d) (h : Seen v s s.scan G) :
    ∀ i ∈ d.premises, ∃ y ∈ s.placed, y.id = i ∧ y.gap = false := by
  intro i hi
  rcases List.mem_append.1 hi with hi | hi
  · rw [hd.providers] at hi
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hi
    simp only [List.mem_filter, declares, Bool.and_eq_true, Bool.not_eq_true'] at hy
    exact ⟨y, hy.1, rfl, hy.2.1.1⟩
  · obtain ⟨f, hf, hi⟩ := List.mem_flatMap.1 hi
    obtain ⟨p, hp, ha, -, -, rfl⟩ := hd.mem.1 hf
    rw [Finding.premises, List.cons_append, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact ⟨p, hp, rfl, (h.view.subjects .dependency none _ rfl p ha).1⟩
    · exact made_premises h hp (ask_says (scopes := none) h hp) .nil hi

theorem Agree.of_finding {ev : List Placed} (ha : Agree s ev d.refs) {f : Finding}
    (hf : f ∈ d.findings) : Agree s ev f.refs :=
  Mitos.Respond.Agree.mono ha fun _ hi => List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hf, hi⟩)

theorem Depends.ok (hd : Depends v s G req about lists counts d) (h : Seen v s s.scan G)
    {ev : List Placed} (ha : Agree s ev d.refs) : d.Ok ev G req.scopes := by
  refine ⟨hd.providers ▸ ids_increasing h.snapshot _, ?_, fun f hf => ?_⟩
  · rw [hd.findings, List.map_map, List.filter_filter]
    exact ids_increasing h.snapshot _
  · have hr := Agree.of_finding ha hf
    obtain ⟨p, hp, -, hc, -, rfl⟩ := hd.mem.1 hf
    refine ⟨made_ok h hp (ask_says (scopes := none) h hp) .nil hr, rfl, rfl, p, ?_, hc⟩
    exact (hr _ (by simp [Finding.refs])).trans (look_eq_some (placed_nodup h.snapshot) hp)

/-- The answers of a finding are its providers. -/
theorem dep_answers (h : Seen v s s.scan G) (hp : p ∈ s.placed) {i : Nat} :
    (∃ a ∈ (dep v s G p).answers, i ∈ a.value.refs) ↔ i ∈ providersOf (v.table s) s p := by
  have hx := ask_says (t := .dependency) (env := none) (scopes := none) h hp
  constructor
  · rintro ⟨a, ha, hi⟩
    obtain ⟨w, hw⟩ := has_witness ha
    obtain ⟨-, d, ⟨q, hq, hd⟩, hv, -⟩ := of_answer h hp hx ha hw
    cases hq
    exact List.mem_flatMap.2 ⟨d, hd, hv ▸ hi⟩
  · intro hi
    obtain ⟨d, hd, hi⟩ := List.mem_flatMap.1 hi
    obtain ⟨a, ha, hv, -⟩ := answer_of h hp hx (fs := []) hp ⟨_, rfl, hd⟩
    exact ⟨a, ha, hv ▸ hi⟩

theorem mem_providers (h : Seen v s s.scan G) (hp : p ∈ s.placed) {i : Nat}
    (hi : i ∈ providersOf (v.table s) s p) :
    ∃ q ∈ s.placed, q.id = i ∧ declares (v.table s) q = true := by
  obtain ⟨d, hd, hi⟩ := List.mem_flatMap.1 hi
  obtain ⟨q, hq, hv, hc⟩ := provider_of h hp hd
  rw [hv, Value.refs, List.mem_singleton] at hi
  exact ⟨q, hq, hi.symm, hc⟩

/-- Each provider that the query is about is one that it lists. -/
theorem Depends.listed (hd : Depends v s G req about lists counts d) (h : Seen v s s.scan G)
    {P : Nat → Prop} (hP : ∀ q ∈ s.placed, q.id ∈ d.refs → P q.id → about q = true) :
    Query.Lists d P := by
  intro f hf a ha i hi
  have hfr : i ∈ d.refs := List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hf, by
    simp only [Finding.refs, List.mem_cons, List.mem_append, List.mem_flatMap]
    exact .inl (.inr ⟨a, ha, .inl hi⟩)⟩)
  obtain ⟨p, hp, -, -, -, rfl⟩ := hd.mem.1 hf
  obtain ⟨q, hq, rfl, hc⟩ := mem_providers h hp ((dep_answers h hp).1 ⟨a, ha, hi⟩)
  by_cases hb : P q.id
  · refine .inl (hd.providers ▸ List.mem_map_of_mem (List.mem_filter.2 ⟨hq, ?_⟩))
    simp [hc, hP q hq hfr hb]
  · exact .inr hb

theorem Depends.reaches (hd : Depends v s G req about lists counts d) (h : Seen v s s.scan G)
    (hp : p ∈ s.placed) (hl : Mitos.Respond.leads (v.table s) s about p = true) :
    Query.Reaches d (dep v s G p) := by
  obtain ⟨i, hi, hq⟩ := List.any_eq_true.1 hl
  obtain ⟨q, hq, ha⟩ := (Option.any_eq_true ..).1 hq
  obtain ⟨a, ha', hi'⟩ := (dep_answers (G := G) h hp).2 hi
  refine ⟨a, ha', i, hi', hd.providers ▸ ?_⟩
  have : q.id = i := by simpa using List.find?_some hq
  subst this
  exact List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_of_find?_eq_some hq, ha⟩)

/-! ## Edges -/

theorem head_lookup (i : Nat) (ps : List Placed) :
    ((lookup (some ·.id) ps).get i).head? = look ps i := by
  simp [lookup_eq, look, List.head?_filter]

theorem leads_eq (about : Placed → Bool) (is : List Nat) :
    leads (v.table s) (lookup (some ·.id) s.placed) about is =
      is.any fun i => (look s.placed i).any fun q => declares (v.table s) q && about q := by
  simp only [leads, head_lookup]

/-- Each support of a finding has one edge, which says what the snapshot does. -/
theorem edge_ok (h : Seen v s s.scan G) (hd : Depends v s G req about lists counts d)
    {ev : List Placed} (ha : Agree s ev d.refs) {y : Finding × Value × Witness}
    (hy : y ∈ d.supports) : ∃ e, edge (lookup (some ·.id) s.placed) y = some e ∧
      e.Ok ev y.1 y.2.1 y.2.2 := by
  simp only [Dependencies.supports, List.mem_flatMap, List.mem_map] at hy
  obtain ⟨f, hf, a, hm, w, hw, rfl⟩ := hy
  have hr := Agree.of_finding ha hf
  obtain ⟨p, hp, hq, -, -, rfl⟩ := hd.mem.1 hf
  have hx := ask_says (t := .dependency) (env := none) (scopes := none) h hp
  obtain ⟨-, x, ⟨q, hq', hx⟩, hv, hk⟩ := of_answer h hp hx hm hw
  cases hq'
  obtain ⟨q, hqm, hvq, -⟩ := provider_of h hp hx
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (h.view.table.dependency_ident p hq)
  have lp := look_eq_some (placed_nodup h.snapshot) hp
  have lq := look_eq_some (placed_nodup h.snapshot) hqm
  have hav : a.value = .occurrence q.id := hv.symm.trans hvq
  refine ⟨{ requiringRepo := p.repo, providingRepo := q.repo, ident := i, scope := p.scope
            through := w.key.support.tail.dropLast.filterMap fun i => (look s.placed i).map (·.repo)
            key := w.key }, ?_, rfl, ⟨p, ?_, rfl, hi.symm, rfl⟩, ⟨q.id, ?_, q, ?_, rfl⟩, ?_⟩
  · simp only [edge, head_lookup, show (dep v s G p).subject = p.id from rfl, lp, hav, Value.refs,
      List.head?_cons, lq, hi, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  · exact (hr _ (by simp [Finding.refs])).trans lp
  · rw [hav]; exact List.mem_singleton_self _
  · refine (hr _ ?_).trans lq
    simp only [Finding.refs, List.mem_cons, List.mem_append, List.mem_flatMap]
    exact .inl (.inr ⟨a, hm, .inl (by rw [hav]; exact List.mem_singleton_self _)⟩)
  · refine (Mitos.Respond.filterMap_look (Mitos.Respond.Agree.mono hr fun i hi => ?_) _).symm
    exact Mitos.Respond.support_refs hm hw (List.mem_of_mem_tail (List.dropLast_subset _ hi))

theorem edges_ok {α β : Type} {f : α → Option β} {P : α → β → Prop} {l : List α}
    (h : ∀ y ∈ l, ∃ e, f y = some e ∧ P y e) :
    l.length = (l.filterMap f).length ∧ ∀ z ∈ l.zip (l.filterMap f), P z.1 z.2 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨e, he, hp⟩ := h y List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.filterMap_cons, he, List.length_cons, h1, List.zip_cons_cons, List.mem_cons,
      forall_eq_or_imp, true_and]
    exact ⟨hp, h2⟩

end

end Mitos.Proofs.Respond
