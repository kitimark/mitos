module

public import Mitos.Proofs.Respond.Trace

@[expose] public section

/-! The body of each query is exact and well formed. -/

namespace Mitos.Proofs.Respond

open Mitos.Impl.Respond
open Mitos.Impl.Rules (lookup)
open Mitos.Query (Topic Gap Reason Finding look Body Dependencies Covers)
open Mitos.Respond (View Agree BodyExact cut look_eq_some placed_nodup providersOf gapsOf)
open Mitos.Rules (Table Scan ids)
open Run (Placed)

variable {v : View} {s : Snapshot} {G : List Gap}

/-! ## The scans that the rules see -/

theorem seen_whole (hs : s.Ok) (hv : v.Ok s) (hG : ∀ g ∈ G, g ∈ gapsOf s) : Seen v s s.scan G :=
  ⟨hs, hv, Snapshot.scan_wellFormed hs, fun _ h => h, hG⟩

theorem seen_cut (hs : s.Ok) (hv : v.Ok s) (hG : ∀ g ∈ G, g ∈ gapsOf s) (scopes : List Scope) :
    Seen v s (cut scopes s.scan) G :=
  ⟨hs, hv, Mitos.Respond.seen_nodup (scopes := some scopes) hs,
    Mitos.Respond.seen_sub (scopes := some scopes), hG⟩

/-! ## What the result needs of a body -/

structure BodyRight (v : View) (s : Snapshot) (G : List Gap) (req : Query.Request) (b : Body) :
    Prop where
  exact : BodyExact v s req G b
  refs : b.refs ⊆ ids s.placed
  premises : ∀ i ∈ b.premises, ∃ y ∈ s.placed, y.id = i ∧ y.gap = false
  /-- Evidence is any part of the snapshot that has all that the body and the gaps name. -/
  ok : ∀ ev, (∀ p ∈ ev, p ∈ s.placed) → Agree s ev b.refs →
    Agree s ev (G.flatMap Gap.refs) → b.Ok ev G req

/-- What a body owes for its result to be well formed, whatever its rules are. -/
structure BodyOk (s : Snapshot) (G : List Gap) (req : Query.Request) (b : Body) : Prop where
  refs : b.refs ⊆ ids s.placed
  premises : ∀ i ∈ b.premises, ∃ y ∈ s.placed, y.id = i ∧ y.gap = false
  ok : ∀ ev, (∀ p ∈ ev, p ∈ s.placed) → Agree s ev b.refs →
    Agree s ev (G.flatMap Gap.refs) → b.Ok ev G req

theorem BodyRight.bodyOk {v : View} {s : Snapshot} {G : List Gap} {req : Query.Request} {b : Body}
    (h : BodyRight v s G req b) : BodyOk s G req b := ⟨h.refs, h.premises, h.ok⟩

theorem look_ev (hs : s.Ok) {ev : List Placed} {is : List Nat} (ha : Agree s ev is) {p : Placed}
    (hp : p ∈ s.placed) (hi : p.id ∈ is) : look ev p.id = some p :=
  (ha _ hi).trans (look_eq_some (placed_nodup hs) hp)

section
variable {scopes : List Scope} {q : Query.Query} {snap : String} {about lists counts : Placed → Bool}
  {d : Dependencies}

theorem Depends.lists_every (hd : Depends v s G ⟨snap, q, scopes⟩ (fun _ => true) lists counts d)
    (h : Seen v s s.scan G) : Query.Lists d fun _ => True :=
  hd.listed h fun _ _ _ _ => rfl

theorem Depends.lists_look (hd : Depends v s G ⟨snap, q, scopes⟩ about lists counts d)
    (h : Seen v s s.scan G) {ev : List Placed} (ha : Agree s ev d.refs) {P : Placed → Prop}
    (hP : ∀ p, P p → about p = true) : Query.Lists d fun i => ∃ p ∈ look ev i, P p :=
  hd.listed h fun p hp hi ⟨y, hy, hPy⟩ => by
    cases Option.mem_unique hy (look_ev h.snapshot ha hp hi)
    exact hP _ hPy

theorem Depends.providers_look (hd : Depends v s G ⟨snap, q, scopes⟩ about lists counts d)
    (h : Seen v s s.scan G) {ev : List Placed} (ha : Agree s ev d.refs) {P : Placed → Prop}
    (hP : ∀ p, about p = true → P p) : ∀ i ∈ d.providers, ∃ p ∈ look ev i, P p := by
  intro i hi
  have hr : i ∈ d.refs := List.mem_append_left _ hi
  rw [hd.providers] at hi
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
  obtain ⟨hp, hc⟩ := List.mem_filter.1 hp
  exact ⟨p, look_ev h.snapshot ha hp hr, hP p (Bool.and_eq_true_iff.1 hc).2⟩

theorem Depends.subject_look (h : Seen v s s.scan G) {ev : List Placed} (ha : Agree s ev d.refs)
    {p : Placed} (hp : p ∈ s.placed) (hf : dep v s G p ∈ d.findings) :
    p ∈ look ev (dep v s G p).subject :=
  look_ev h.snapshot ha hp (List.mem_append_right _ (List.mem_flatMap.2
    ⟨_, hf, List.mem_append_left _ List.mem_cons_self⟩))

end

theorem countP_false {α : Type} (l : List α) : l.countP (fun _ => false) = 0 := by
  induction l <;> simp_all

theorem body_right (hs : s.Ok) (hv : v.Ok s) (hG : ∀ g ∈ G, g ∈ gapsOf s) (req : Query.Request)
    (hq : req.query.aboutImports = false) :
    BodyRight v s G req (body (v.table s) (v.clients s) s s.scan G req) := by
  have h := seen_whole hs hv hG
  obtain ⟨snap, q, scopes⟩ := req
  cases q with
  | trace repo path byte env =>
    simp only [body]
    have hc := seen_cut hs hv hG scopes
    have ha := @mem_excluded s hs repo path
    rcases trace_cases (v := v) (G := G) (scopes := scopes) hs repo path byte env with
      ⟨hw, ht⟩ | ⟨hw, hn, ht⟩ | ⟨p, hp, hr, hpa, hcv, hq, hn, ht⟩ | ⟨hl, ht⟩ <;> rw [ht]
    · refine ⟨⟨hw, fun _ => ha⟩, List.nil_subset _, by simp [Body.premises], fun ev he ha' hg' => ?_⟩
      refine ⟨?_, sortBy_increasing _, fun p hp hr hpa => ?_⟩
      · exact (Mitos.Respond.fileGaps_eq hg' repo path).symm
      · have := Mitos.Respond.wasRead_of_placed (he p hp)
        rw [hr, hpa, hw] at this; cases this
    · refine ⟨⟨hw, hn, fun _ => ha, fun _ => mem_clients⟩, fun i hi => ?_, fun i hi => ?_,
        fun ev _ ha' hg' => ⟨(Mitos.Respond.fileGaps_eq hg' repo path).symm, sortBy_increasing _,
          sortBy_increasing _, fun c hc => ?_⟩⟩
      · obtain ⟨c, hc, hi⟩ := List.mem_flatten.1 hi
        obtain ⟨y, hy, rfl, -⟩ := (clients_of (mem_clients.1 hc)).2 i hi
        exact List.mem_map_of_mem hy
      · obtain ⟨c, hc, hi⟩ := List.mem_flatten.1 hi
        exact (clients_of (mem_clients.1 hc)).2 i hi
      · obtain ⟨p, hp, hr, hpa, hh⟩ := (clients_of (mem_clients.1 hc)).1
        exact ⟨p.id, hh, p, look_ev hs ha' hp (List.mem_flatten.2 ⟨c, hc, List.mem_of_mem_head? hh⟩), hr, hpa⟩
    · refine ⟨⟨hn, site_exact hc hp⟩, ?_, ?_, fun ev _ ha' _ => site_ok hc hp hr hpa hcv ha'⟩
      · intro i hi
        rcases List.mem_cons.1 hi with rfl | hi
        · exact List.mem_map_of_mem hp
        · obtain ⟨f, hf, hi⟩ := List.mem_flatMap.1 hi
          obtain ⟨t, -, rfl⟩ := List.mem_map.1 hf
          exact made_refs hc hp (one_says hc hp t) ordered hi
      · have hg := (hv.subjects .operation none _ rfl p hq).1
        intro i hi
        rcases List.mem_cons.1 hi with rfl | hi
        · exact ⟨p, hp, rfl, hg⟩
        · obtain ⟨f, hf, hi⟩ := List.mem_flatMap.1 hi
          obtain ⟨t, -, rfl⟩ := List.mem_map.1 hf
          rw [Finding.premises, List.cons_append, List.mem_cons] at hi
          rcases hi with rfl | hi
          · exact ⟨p, hp, rfl, hg⟩
          · obtain ⟨y, hy, hi⟩ := made_premises hc hp (one_says hc hp t) ordered hi
            exact ⟨y, hc.sub y hy, hi⟩
    · have site : ∀ i ∈ Mitos.Respond.sitesAt (v.table s) s repo path byte, ∃ p ∈ s.placed,
          p.id = i ∧ (v.table s).asks .operation p = true ∧ p.repo = repo ∧ p.path = path ∧
            Covers p byte := fun i hi => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
        simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
        exact ⟨p, hp.1, rfl, hp.2.1.1.1, hp.2.1.1.2, hp.2.1.2, hp.2.2⟩
      refine ⟨rfl, fun i hi => ?_, fun i hi => ?_, fun ev _ ha' _ => ⟨hl, ids_increasing hs _,
        fun i hi => ?_⟩⟩
      · obtain ⟨p, hp, rfl, -⟩ := site i hi; exact List.mem_map_of_mem hp
      · obtain ⟨p, hp, rfl, hq, -⟩ := site i hi
        exact ⟨p, hp, rfl, (hv.subjects .operation none _ rfl p hq).1⟩
      · obtain ⟨p, hp, rfl, -, hr, hpa, hcv⟩ := site i hi
        exact ⟨p, look_ev hs ha' hp hi, hr, hpa, hcv⟩
  | providers =>
    simp only [body]
    have hd := depends_right (G := G) ⟨snap, .providers, scopes⟩ (fun _ => true)
      (Mitos.Respond.leads (v.table s) s fun _ => true) (fun _ => true)
      (fun p => leads_eq (v := v) (s := s) (fun _ => true) _) fun p => (Bool.true_and _).symm
    refine ⟨hd.exact h, hd.refs h, hd.premises h, fun ev _ ha _ => ⟨hd.ok h ha, hd.lists_every h,
      fun f hf => ?_⟩⟩
    obtain ⟨p, hp, -, -, hl, rfl⟩ := hd.mem.1 hf
    exact hd.reaches h hp hl
  | consumers kind key =>
    simp only [body]
    have hd := depends_right (v := v) (s := s) (G := G) ⟨snap, .consumers kind key, scopes⟩
      (fun p => decide (Query.Names kind key p))
      (fun p => Mitos.Respond.leads (v.table s) s (fun p => decide (Query.Names kind key p)) p ||
        ((providersOf (v.table s) s p).isEmpty && decide (Query.Names kind key p)))
      (fun _ => false) (c := fun _ _ => false)
      (l := fun p is => leads (v.table s) (lookup (some ·.id) s.placed)
        (fun p => decide (Query.Names kind key p)) is ||
          (is.isEmpty && decide (Query.Names kind key p)))
      (fun p => by simp only [leads_eq]; rfl)
      fun p => (Bool.false_and _).symm
    refine ⟨hd.exact h, hd.refs h, hd.premises h, fun ev _ ha _ => ⟨hd.ok h ha, ?_,
      hd.providers_look h ha fun p hp => of_decide_eq_true hp,
      hd.lists_look h ha fun p hp => decide_eq_true hp, fun f hf => ?_⟩⟩
    · exact hd.unlisted.trans (by simp)
    · have hf' := hf
      obtain ⟨p, hp, -, -, hl, rfl⟩ := hd.mem.1 hf
      rcases Bool.or_eq_true_iff.1 hl with hl | hl
      · exact .inl (hd.reaches h hp hl)
      · simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hl
        refine .inr ⟨List.eq_nil_iff_forall_not_mem.2 fun a ha' => ?_, p,
          Depends.subject_look h ha hp hf', hl.2⟩
        obtain ⟨w, hw⟩ := has_witness ha'
        obtain ⟨-, x, ⟨q, hq, hx⟩, -⟩ := of_answer h hp (ask_says (scopes := none) h hp) ha' hw
        cases hq
        obtain ⟨q, -, hv', -⟩ := provider_of h hp hx
        have : q.id ∈ providersOf (v.table s) s p :=
          List.mem_flatMap.2 ⟨x, hx, by rw [hv']; exact List.mem_singleton_self _⟩
        rw [hl.1] at this; cases this
  | explain consumer provider =>
    simp only [body]
    have hd := depends_right (v := v) (s := s) (G := G) ⟨snap, .explain consumer provider, scopes⟩
      (·.repo == provider)
      (fun p => p.repo == consumer &&
        Mitos.Respond.leads (v.table s) s (·.repo == provider) p) (·.repo == consumer)
      (c := fun p is => p.repo == consumer && is.isEmpty)
      (l := fun p is => p.repo == consumer &&
        leads (v.table s) (lookup (some ·.id) s.placed) (·.repo == provider) is)
      (fun p => by simp only [leads_eq]; rfl) fun p => rfl
    refine ⟨hd.exact h, hd.refs h, hd.premises h, fun ev _ ha _ => ⟨hd.ok h ha,
      hd.providers_look h ha fun p hp => by simpa using hp,
      hd.lists_look h ha fun p hp => by simpa using hp, fun f hf => ?_⟩⟩
    have hf' := hf
    obtain ⟨p, hp, -, -, hl, rfl⟩ := hd.mem.1 hf
    obtain ⟨hc, hl⟩ := Bool.and_eq_true_iff.1 hl
    exact ⟨hd.reaches h hp hl, p, Depends.subject_look h ha hp hf', by simpa using hc⟩
  | impact | path => cases hq
  | graph =>
    simp only [body]
    have hd := depends_right (v := v) (s := s) (G := G) ⟨snap, .graph, scopes⟩ (fun _ => true)
      (fun _ => true) (fun _ => false) (l := fun _ _ => true) (c := fun _ _ => false)
      (fun p => rfl) fun p => (Bool.false_and _).symm
    dsimp only at hd
    generalize depends _ _ _ _ _ _ _ = d at hd
    have key : ∀ e ∈ d.supports.filterMap (edge (lookup (some ·.id) s.scan.placed)),
        e.key.support ⊆ d.refs := by
      intro e he
      obtain ⟨y, hy, he⟩ := List.mem_filterMap.1 he
      obtain ⟨e', he', hok⟩ := edge_ok h hd (ev := s.placed) (fun _ _ => rfl) hy
      cases he.symm.trans he'
      rw [hok.1]
      simp only [Dependencies.supports, List.mem_flatMap, List.mem_map] at hy
      obtain ⟨f, hf, a, ha, w, hw, rfl⟩ := hy
      exact fun i hi => List.mem_append_right _ (List.mem_flatMap.2
        ⟨f, hf, Mitos.Respond.support_refs ha hw hi⟩)
    have sub : d.refs ++ (d.supports.filterMap (edge (lookup (some ·.id) s.scan.placed))).flatMap
        (·.key.support) ⊆ d.refs := fun i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · exact hi
      · obtain ⟨e, he, hi⟩ := List.mem_flatMap.1 hi; exact key e he hi
    refine ⟨hd.exact h, fun i hi => hd.refs h (sub hi), hd.premises h, fun ev _ ha _ => ?_⟩
    have ha : Agree s ev d.refs := Mitos.Respond.Agree.mono ha (List.subset_append_left _ _)
    obtain ⟨h1, h2⟩ := edges_ok (P := fun y (e : Query.RepoEdge) => e.Ok ev y.1 y.2.1 y.2.2) fun y hy =>
      edge_ok h hd ha hy
    exact ⟨hd.ok h ha, rfl, by rw [hd.unlisted]; simp, hd.lists_every h, h1, h2⟩

end Mitos.Proofs.Respond
