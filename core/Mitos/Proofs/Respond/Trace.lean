module

public import Mitos.Proofs.Respond.Depends

@[expose] public section

/-! A trace: the findings of one call, and what is said when the position holds none. -/

namespace Mitos.Proofs.Respond

open Mitos.Impl.Respond
open Mitos.Query (Topic Gap Reason Finding Witness Answer look Increasing Covers fileGaps Excluded)
open Mitos.Respond (View Agree Gives question FindingExact seen cut look_eq_some placed_nodup
  wasRead excludedAt sitesAt)
open Mitos.Rules (Table Scan Value ids)
open Run (Placed)

variable {v : View} {s : Snapshot} {G : List Gap} {env : Option String} {p : Placed}
  {scopes : List Scope}

/-! ## The findings -/

/-- What the rules say of a topic, among the observations in scope. -/
abbrev said (v : View) (s : Snapshot) (G : List Gap) (scopes : List Scope) (env : Option String)
    (p : Placed) (t : Topic) : Said :=
  ask (v.table s) (cut scopes s.scan) (held s (cut scopes s.scan) G) t env p

/-- The findings before what they rest on is known. -/
abbrev drafts (v : View) (s : Snapshot) (G : List Gap) (scopes : List Scope) (env : Option String)
    (p : Placed) : List Finding :=
  Topic.ofTrace.map fun t => draft (Mitos.Respond.known s) env p.id t (said v s G scopes env p t)

abbrev one (v : View) (s : Snapshot) (G : List Gap) (scopes : List Scope) (env : Option String)
    (p : Placed) (t : Topic) : Finding :=
  made s (drafts v s G scopes env p) t env p (said v s G scopes env p t)

theorem findings_eq : findings (v.table s) (cut scopes s.scan) (held s (cut scopes s.scan) G)
    (environments s.placed) env p = Topic.ofTrace.map (one v s G scopes env p) := by
  simp only [findings, said_wanted _ _ _ _ _ (wanted _ _)]
  exact List.map_map ..

theorem ordered : Ordered (drafts v s G scopes env p) := by
  refine List.pairwise_map.2 ?_
  show Topic.ofTrace.Pairwise fun a b : Topic => a.index < b.index
  decide

theorem one_says (h : Seen v s (cut scopes s.scan) G) (hp : p ∈ s.placed) (t : Topic) :
    Says v s (cut scopes s.scan) G t env p (said v s G scopes env p t) :=
  ask_says (scopes := some scopes) h hp

theorem blockers_eq (f : Finding) : f.blockers (Topic.ofTrace.map (one v s G scopes env p)) =
    f.blockers (drafts v s G scopes env p) := by
  simp only [Finding.blockers, List.filter_map, List.map_map]
  have : ∀ t, (one v s G scopes env p t).settled =
      (draft (Mitos.Respond.known s) env p.id t (said v s G scopes env p t)).settled := fun t =>
    made_settled ordered
  simp only [Function.comp_def, this]
  rfl

theorem gives_one (h : Seen v s (cut scopes s.scan) G) (hp : p ∈ s.placed)
    (hm : p ∈ (cut scopes s.scan).placed) {t : Topic} {d : Rules.Derivation}
    (hd : Gives (v.table s) (cut scopes s.scan) t env p d) :
    ∃ a ∈ (one v s G scopes env p t).answers, a.value = d.value ∧
      ∃ w ∈ a.witnesses, w.key = d.key := answer_of h hp (one_says h hp t) hm hd

theorem joins (h : Seen v s (cut scopes s.scan) G) (hp : p ∈ s.placed) {t : Topic} {a : Answer}
    (ha : a ∈ (one v s G scopes env p t).answers) :
    Query.Joins (Topic.ofTrace.map (one v s G scopes env p)) a := by
  have mem {t} (ht : t ∈ Topic.ofTrace) : one v s G scopes env p t ∈
      Topic.ofTrace.map (one v s G scopes env p) := List.mem_map_of_mem ht
  have tk : ∀ {w}, w ∈ a.witnesses → ∃ d, Gives (v.table s) (cut scopes s.scan) t env p d ∧
      d.value = a.value ∧ d.key = w.key ∧ p ∈ (cut scopes s.scan).placed ∧
        t.takes a.value = true := fun hw => by
    obtain ⟨hm, d, hd, hv, hk⟩ := of_answer h hp (one_says h hp t) ha hw
    exact ⟨d, hd, hv, hk, hm, hv ▸ (h.view.values _ h.scan t env p d hd).1⟩
  unfold Query.Joins
  split
  · next n hn =>
    intro w hw
    obtain ⟨d, hd, hv, hk, hm, ht⟩ := tk hw
    rw [hn] at ht
    cases t <;> simp [Query.Topic.takes] at ht
    obtain ⟨d', i, y, hd', hv', hi⟩ := h.view.definition _ h.scan p d hd
    obtain ⟨b, hb, hbv, -⟩ := gives_one (G := G) (env := env) (t := .registrations) h hp hm hd'
    refine ⟨_, mem (by decide), rfl, b, hb, i, ?_, ?_⟩
    · rw [hbv, hv']; exact List.mem_singleton_self _
    · rw [← hk]; exact hi
  · next g n hn =>
    obtain ⟨w0, hw0⟩ := has_witness ha
    refine ⟨?_, fun w hw => ?_⟩
    · obtain ⟨d, hd, hv, hk, hm, ht⟩ := tk hw0
      rw [hn] at ht
      cases t <;> simp [Query.Topic.takes] at ht
      obtain ⟨⟨d', hd', hv'⟩, -⟩ := h.view.source _ h.scan env p d g n hd (hv.trans hn)
      obtain ⟨b, hb, hbv, -⟩ := gives_one (G := G) (env := env) (t := .definitions) h hp hm hd'
      exact ⟨_, mem (by decide), b, hb, hbv.trans hv'⟩
    · obtain ⟨d, hd, hv, hk, hm, ht⟩ := tk hw
      rw [hn] at ht
      cases t <;> simp [Query.Topic.takes] at ht
      obtain ⟨-, ⟨d1, i, y, hd1, hv1, hi, hy⟩, d2, hd2, hs⟩ :=
        h.view.source _ h.scan env p d g n hd (hv.trans hn)
      obtain ⟨b, hb, hbv, -⟩ := gives_one (G := G) (env := env) (t := .registrations) h hp hm hd1
      obtain ⟨c, hc, -, x, hx, hxk⟩ := gives_one (G := G) (t := .destination) h hp hm hd2
      refine ⟨⟨_, mem (by decide), b, hb, ?_⟩, _, mem (by decide), rfl, x,
        List.mem_flatMap.2 ⟨c, hc, hx⟩, ?_⟩
      · rw [hbv, hv1, ← hk]; exact ⟨hi, hy⟩
      · rw [hxk, ← hk]; exact hs
  · trivial

/-- **The findings of a call are well formed together.** -/
theorem site_ok (h : Seen v s (cut scopes s.scan) G) (hp : p ∈ s.placed) {ev : List Placed}
    {repo path : String} {byte : Nat} (hr : p.repo = repo) (hpa : p.path = path)
    (hc : Covers p byte) (ha : Agree s ev (Query.Trace.refs
      (.site p.id (Topic.ofTrace.map (one v s G scopes env p))))) :
    (Query.Trace.site p.id (Topic.ofTrace.map (one v s G scopes env p))).Ok ev G scopes repo path
      byte env := by
  refine ⟨⟨p, ?_, hr, hpa, hc⟩, by rw [List.map_map]; rfl, fun f hf => ?_⟩
  · exact (ha _ (by simp [Query.Trace.refs])).trans (look_eq_some (placed_nodup h.snapshot) hp)
  have hag : Agree s ev f.refs := Mitos.Respond.Agree.mono ha fun i hi =>
    List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, hi⟩)
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hf
  rw [blockers_eq]
  refine ⟨made_ok h hp (one_says h hp t) ordered hag, rfl, rfl, ?_, ?_, ?_, fun a ha => joins h hp ha,
    fun j hj => ?_⟩
  · rintro ⟨ht, rfl⟩
    refine List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_
    obtain ⟨w, hw⟩ := has_witness ha
    obtain ⟨-, d, ⟨q, hq, -⟩, -⟩ := of_answer h hp (one_says h hp t) ha hw
    have ht : t.takesEnv = true := ht
    cases t <;> simp [question, Query.Topic.takesEnv] at hq ht
  · intro ht a ha
    obtain rfl : t = .contract := ht
    obtain ⟨w, hw⟩ := has_witness ha
    obtain ⟨hm, d, hd, hv, -⟩ := of_answer h hp (one_says h hp _) ha hw
    obtain ⟨d', hd', hv'⟩ := h.view.contract _ h.scan p d hd
    obtain ⟨b, hb, hbv, -⟩ := gives_one (G := G) (env := env) (t := .operation) h hp hm hd'
    exact ⟨_, List.mem_map_of_mem (by decide : Topic.operation ∈ Topic.ofTrace), rfl,
      List.mem_map.2 ⟨b, hb, hbv.trans (hv'.trans hv)⟩⟩
  · refine Mitos.Respond.eq_of_pairwise Mitos.Respond.reason_asymm
      (.sublist List.filter_sublist (sortBy_increasing _)) (blockers_increasing ordered _) fun r => ?_
    rw [List.mem_filter, mem_reasons ordered]
    constructor
    · rintro ⟨hr | hr, hn⟩
      · rw [reasons_plain hr] at hn; cases hn
      · exact hr
    · intro hr
      refine ⟨.inr hr, ?_⟩
      obtain ⟨g, -, -, -, rfl⟩ := mem_blockers.1 hr; rfl
  · obtain ⟨y, hy, rfl, -⟩ := made_premises h hp (one_says h hp t) ordered hj
    obtain ⟨hy, hs⟩ := List.mem_filter.1 hy
    refine ⟨y, ?_, List.contains_iff_mem.1 hs⟩
    refine (hag _ ?_).trans (look_eq_some (placed_nodup h.snapshot) hy)
    simp only [List.mem_append, List.mem_flatMap] at hj
    simp only [Finding.refs, List.mem_cons, List.mem_append, List.mem_flatMap]
    rcases hj with ⟨w, hw, hj⟩ | ⟨r, hr, hj⟩
    · obtain ⟨a, ha, hw⟩ := List.mem_flatMap.1 hw
      exact .inl (.inr ⟨a, ha, .inr ⟨w, hw, hj⟩⟩)
    · exact .inr ⟨r, hr, by cases r <;> first | exact hj | cases hj⟩

theorem site_exact (h : Seen v s (cut scopes s.scan) G) (hp : p ∈ s.placed) :
    ∀ f ∈ Topic.ofTrace.map (one v s G scopes env p),
      FindingExact v s G (cut scopes s.scan) env f := by
  intro f hf
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hf
  exact made_exact h hp (one_says h hp t) ordered

/-! ## No call at the position -/

theorem fileGaps_here (hs : s.Ok) (repo path : String) :
    fileGaps (s.placed.filter fun p => p.repo == repo && p.path == path) G repo path =
      fileGaps s.placed G repo path := by
  refine congrArg (List.map _) (List.filter_congr fun g _ => ?_)
  obtain ⟨g, n⟩ := g
  cases g with
  | form i =>
    simp only [Query.Gap.hides]
    cases hl : look s.placed i with
    | none =>
      rw [show look (s.placed.filter _) i = none from List.find?_eq_none.2 fun y hy =>
        List.find?_eq_none.1 hl y (List.mem_filter.1 hy).1]
    | some y =>
      have hy := List.mem_of_find?_eq_some hl
      obtain rfl : y.id = i := by simpa using List.find?_some hl
      by_cases hc : (y.repo == repo && y.path == path) = true
      · rw [look_eq_some ((List.filter_sublist.map _).nodup (placed_nodup hs))
          (List.mem_filter.2 ⟨hy, hc⟩)]
      · have : look (s.placed.filter fun p => p.repo == repo && p.path == path) y.id = none := by
          refine List.find?_eq_none.2 fun z hz he => hc ?_
          obtain ⟨hz, hc⟩ := List.mem_filter.1 hz
          rwa [List.inj_on_of_nodup_map (placed_nodup hs) hz hy (by simpa using he)] at hc
        simp [this, Bool.eq_false_iff.2 hc]
  | _ => rfl

/-- An extractor has one reason for a file. -/
theorem mem_excluded (hs : s.Ok) {repo path : String} {x : Excluded} :
    x ∈ sortBy Excluded.order (excludedAt s repo path) ↔ x ∈ excludedAt s repo path := by
  refine mem_sortBy fun a ha b hb he => ?_
  have he : a.extractor = b.extractor := Std.LawfulEqOrd.eq_of_compare he
  have file {a : Excluded} (ha : a ∈ excludedAt s repo path) :
      (⟨some a.extractor, repo, path, .excluded a.why⟩ : Snapshot.File) ∈ s.files := by
    obtain ⟨f, hf, ha⟩ := List.mem_filterMap.1 ha
    split at ha
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      split at ha
      · next h1 h2 =>
        cases ha
        obtain ⟨e, r, pa, o⟩ := f
        obtain ⟨rfl, rfl⟩ := hc
        cases h1; cases h2
        exact hf
      · cases ha
    · cases ha
  have := List.inj_on_of_nodup_map hs.records (file ha) (file hb) (by simp [he])
  obtain ⟨_, _⟩ := a
  obtain ⟨_, _⟩ := b
  simp_all

theorem mem_clients {s : Snapshot} {repo path : String} {c : List Nat} :
    c ∈ clients (v.clients s) s.scan (s.placed.filter fun p => p.repo == repo && p.path == path) ↔
      c ∈ Mitos.Respond.clientsAt v s repo path := by
  simp only [clients, Mitos.Proofs.Rules.chainsAt_eq]
  exact mem_sortBy fun a _ b _ he => Std.LawfulEqOrd.eq_of_compare he

/-- A client starts at an observation of the file, and holds observations of the scan that are no gaps. -/
theorem clients_of {s : Snapshot} {repo path : String} {c : List Nat}
    (h : c ∈ Mitos.Respond.clientsAt v s repo path) :
    (∃ p ∈ s.placed, p.repo = repo ∧ p.path = path ∧ p.id ∈ c.head?) ∧
      ∀ i ∈ c, ∃ y ∈ s.placed, y.id = i ∧ y.gap = false := by
  have ext {steps : List Rules.Step} : ∀ {c d : List Placed}, d ∈ Rules.extend s.placed steps c →
      c <+: d ∧ ∀ y ∈ d, y ∈ c ∨ y ∈ s.placed ∧ y.gap = false := by
    induction steps with
    | nil => intro c d hd; cases List.mem_singleton.1 hd; exact ⟨List.prefix_rfl, fun y hy => .inl hy⟩
    | cons st rest ih =>
      intro c d hd
      obtain ⟨q, hq, hd⟩ := List.mem_flatMap.1 hd
      obtain ⟨hq, ht⟩ := List.mem_filter.1 hq
      obtain ⟨h1, h2⟩ := ih hd
      refine ⟨(List.prefix_append _ _).trans h1, fun y hy => ?_⟩
      rcases h2 y hy with hy | hy
      · rcases List.mem_append.1 hy with hy | hy
        · exact .inl hy
        · cases List.mem_singleton.1 hy
          simp only [Rules.Step.takes, Bool.and_eq_true, Bool.not_eq_true'] at ht
          exact .inr ⟨hq, ht.1.1.1.1⟩
      · exact .inr hy
  obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hp
  unfold Rules.chainsAt at hd
  split at hd
  · cases hd
  · split at hd
    · next ht =>
      obtain ⟨⟨r, rfl⟩, h2⟩ := ext hd
      refine ⟨⟨p, hp.1, hp.2.1, hp.2.2, by simp [ids]⟩, fun i hi => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hi
      rcases h2 y hy with hy | hy
      · cases List.mem_singleton.1 hy
        simp only [Rules.Step.takes, Bool.and_eq_true, Bool.not_eq_true'] at ht
        exact ⟨p, hp.1, rfl, ht.1.1.1.1⟩
      · exact ⟨y, hy.1, rfl, hy.2⟩
    · cases hd

/-! ## The whole trace -/

/-- The three ways in which a trace ends. -/
theorem trace_cases (hs : s.Ok) (repo path : String) (byte : Nat) (env : Option String) :
    let t := trace (v.table s) (v.clients s) s s.scan G scopes repo path byte env
    (wasRead s repo path = false ∧ t = .noFile (fileGaps s.placed G repo path)
      (sortBy Excluded.order (excludedAt s repo path))) ∨
    (wasRead s repo path = true ∧ sitesAt (v.table s) s repo path byte = [] ∧
      t = .noSite (fileGaps s.placed G repo path)
        (sortBy Excluded.order (excludedAt s repo path)) (clients (v.clients s) s.scan
          (s.placed.filter fun p => p.repo == repo && p.path == path))) ∨
    (∃ p ∈ s.placed, p.repo = repo ∧ p.path = path ∧ Covers p byte ∧
      (v.table s).asks .operation p = true ∧ sitesAt (v.table s) s repo path byte = [p.id] ∧
      t = .site p.id (Topic.ofTrace.map (one v s G scopes env p))) ∨
    2 ≤ (sitesAt (v.table s) s repo path byte).length ∧
      t = .choose (sitesAt (v.table s) s repo path byte) := by
  have hh : (s.placed.filter fun p => p.repo == repo && p.path == path).filter
      (fun p => (v.table s).asks .operation p && decide (Covers p byte)) =
        s.placed.filter fun p => (v.table s).asks .operation p && p.repo == repo &&
          p.path == path && decide (Covers p byte) := by
    rw [List.filter_filter]
    refine List.filter_congr fun p _ => ?_
    cases (v.table s).asks .operation p <;> cases (p.repo == repo) <;> cases (p.path == path) <;> simp
  intro t
  have ht : t = trace (v.table s) (v.clients s) s s.scan G scopes repo path byte env := rfl
  simp only [trace, show s.scan.placed = s.placed from rfl, fileGaps_here hs, hh] at ht
  by_cases hw : wasRead s repo path = true
  · rw [hw, ite_eq_left rfl] at ht
    cases hl : s.placed.filter fun p => (v.table s).asks .operation p && p.repo == repo &&
        p.path == path && decide (Covers p byte) with
    | nil => rw [hl] at ht; exact .inr (.inl ⟨hw, by simp [sitesAt, hl, ids], ht⟩)
    | cons p l =>
      have hp : p ∈ s.placed.filter _ := hl ▸ List.mem_cons_self
      simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
      cases l with
      | nil =>
        rw [hl] at ht
        exact .inr (.inr (.inl ⟨p, hp.1, hp.2.1.1.2, hp.2.1.2, hp.2.2, hp.2.1.1.1,
          by simp [sitesAt, hl, ids], ht.trans (congrArg (Query.Trace.site p.id) findings_eq)⟩))
      | cons p' l =>
        rw [hl] at ht
        exact .inr (.inr (.inr ⟨by simp [sitesAt, hl, ids], ht.trans (by simp [sitesAt, hl])⟩))
  · rw [ite_eq_right hw] at ht
    exact .inl ⟨by simpa using hw, ht⟩

end Mitos.Proofs.Respond
