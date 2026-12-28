module

public import Mitos.Core.Respond.Unique

public section

/-!
# What follows from the statements

No statement mentions a status or an edge, since `Query.Result.Ok` works both out from the rest of the
result. The theorems here say that what it works out is what `Mitos.Rules` says: a support is
confirmed exactly when its question is `Supported` and no AI is behind it, and the edges are those of
`Rules.edgeOf`.
-/

namespace Mitos.Respond

open Run (Placed)
open Query (Topic Gap Finding Dependencies Body Request Result Witness look origins)
open Rules (Scan Question ids derivations gapsAt unlinkedAt Clear Settled Supported)

/-! ## What a finding says of the rules -/

/-- A finding of a question `q` at the observation `p`. -/
structure Holds (v : View) (s : Snapshot) (S : Scan) (f : Finding) (q : Question) (p : Placed) :
    Prop where
  answers : ∀ x, x ∈ (f.answers.flatMap fun a => a.witnesses.map fun w => (a.value, w.key)) ↔
    x ∈ (derivations (v.table s) S.placed q p).map fun d => (d.value, d.key)
  assumes : ∀ w ∈ f.witnesses, ∀ d ∈ derivations (v.table s) S.placed q p, d.key = w.key →
    ∀ a, a ∈ w.assumes ↔ a ∈ d.origins
  one     : f.outcome = .one ↔ f.answers.length = 1
  values  : (f.answers.map (·.value)).Nodup
  some'   : ∀ a ∈ f.answers, a.witnesses ≠ []
  gaps    : f.gaps = [] ↔ gapsAt (v.table s) S q p = []
  open'   : f.hasOpen = false ↔ unlinkedAt (v.table s) S.placed q p = []

theorem mem_witnesses {f : Finding} {w : Witness} :
    w ∈ f.witnesses ↔ ∃ a ∈ f.answers, w ∈ a.witnesses := List.mem_flatMap

theorem Holds.derived {v s S f q p} (h : Holds v s S f q p) {w : Witness} (hw : w ∈ f.witnesses) :
    ∃ d ∈ derivations (v.table s) S.placed q p, d.key = w.key := by
  obtain ⟨a, ha, hwa⟩ := mem_witnesses.1 hw
  obtain ⟨d, hd, he⟩ := List.mem_map.1 ((h.answers (a.value, w.key)).1
    (mem_pairs.2 ⟨a, ha, rfl, List.mem_map_of_mem hwa⟩))
  exact ⟨d, hd, (Prod.mk.inj he).2⟩

theorem Holds.witness {v s S f q p} (h : Holds v s S f q p) {d : Rules.Derivation}
    (hd : d ∈ derivations (v.table s) S.placed q p) :
    ∃ a ∈ f.answers, a.value = d.value ∧ ∃ w ∈ a.witnesses, w.key = d.key := by
  obtain ⟨a, ha, hv, hk⟩ := mem_pairs.1 ((h.answers (d.value, d.key)).2 (List.mem_map_of_mem hd))
  obtain ⟨w, hw, e⟩ := List.mem_map.1 hk
  exact ⟨a, ha, hv, w, hw, e⟩

/-- One value, for a question that has an answer. -/
theorem Holds.one_iff {v s S f q p} (h : Holds v s S f q p) (hn : f.answers ≠ []) :
    f.outcome = .one ↔ ∃ x, ∀ d ∈ derivations (v.table s) S.placed q p, d.value = x := by
  rw [h.one]
  constructor
  · intro hl
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hl
    refine ⟨a.value, fun d hd => ?_⟩
    obtain ⟨b, hb, hv, -⟩ := h.witness hd
    rw [ha, List.mem_singleton] at hb
    rw [← hv, hb]
  · rintro ⟨x, hx⟩
    have all : ∀ a ∈ f.answers, a.value = x := fun a ha => by
      obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (h.some' a ha)
      obtain ⟨d, hd, he⟩ := List.mem_map.1 ((h.answers (a.value, w.key)).1
        (mem_pairs.2 ⟨a, ha, rfl, List.mem_map_of_mem hw⟩))
      exact (Prod.mk.inj he).1 ▸ hx d hd
    have hv := h.values
    match hf : f.answers, hn with
    | [a], _ => rfl
    | a :: b :: l, _ =>
      rw [hf] at hv all
      simp [all a (by simp), all b (by simp)] at hv

theorem Holds.settled_iff {v s S f q p} (h : Holds v s S f q p) (hr : f.topic ≠ .registrations)
    (hd : f.topic ≠ .definitions) : f.settled = true ↔ Settled (v.table s) S q p := by
  have ai : (f.witnesses.any fun w => w.assumes.all (!·.isAI)) = true ↔
      ∃ d ∈ derivations (v.table s) S.placed q p, ∀ a ∈ d.origins, a.isAI = false := by
    simp only [List.any_eq_true, List.all_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨w, hw, ha⟩
      obtain ⟨d, hd, hk⟩ := h.derived hw
      exact ⟨d, hd, fun a m => ha a ((h.assumes w hw d hd hk a).2 m)⟩
    · rintro ⟨d, hd, ha⟩
      obtain ⟨a, hfa, -, w, hw, hk⟩ := h.witness hd
      have hw := mem_witnesses.2 ⟨a, hfa, hw⟩
      exact ⟨w, hw, fun x m => ha x ((h.assumes w hw d hd hk.symm x).1 m)⟩
  simp only [Finding.settled, hr, hd, decide_false, Bool.false_or, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, List.isEmpty_iff, ai, h.gaps, h.open', Settled, Clear]
  constructor
  · rintro ⟨a, ⟨b, c⟩, d, hd, hx⟩
    obtain ⟨y, hy, -⟩ := h.witness hd
    exact ⟨⟨(h.one_iff (List.ne_nil_of_mem hy)).1 b, c, a⟩, d, hd, hx⟩
  · rintro ⟨⟨b, c, a⟩, d, hd, hx⟩
    obtain ⟨y, hy, -⟩ := h.witness hd
    exact ⟨a, ⟨(h.one_iff (List.ne_nil_of_mem hy)).2 b, c⟩, d, hd, hx⟩

/-! ## From the statements -/

/-- Each gap of the rules that a question can meet stands behind one of the result. -/
theorem gap_listed {v : View} {s : Snapshot} {env : Option String} {scopes : Option (List Scope)}
    {t : Topic} {q : Question} (hq : question t env = some q) {p : Placed} {g : Rules.Gap}
    (hg : g ∈ gapsAt (v.table s)
      (scopes.elim s.scan (cut · s.scan)) q p) :
    ∃ x ∈ gapsOf s, g ∈ meaning s x := by
  have hs : ∀ x ∈ (scopes.elim s.scan
      (cut · s.scan)).placed, x ∈ s.placed := by
    cases scopes with
    | none => exact fun x h => h
    | some l => exact fun x h => (List.mem_filter.1 h).1
  have hk : (scopes.elim s.scan
      (cut · s.scan)).skipped = s.unread := by cases scopes <;> rfl
  have hi : (scopes.elim s.scan
      (cut · s.scan)).incomplete = s.scan.incomplete := by
    cases scopes <;> rfl
  revert hg hs hk hi
  generalize scopes.elim s.scan (cut · s.scan) = S
  intro hg hs hk hi
  unfold gapsAt at hg
  split at hg
  · obtain ⟨hm, hc⟩ := List.mem_filter.1 hg
    simp only [Scan.gaps, List.mem_append, List.mem_map, List.mem_filter, hk, hi] at hm
    simp only [gapsOf, List.mem_append]
    rcases hm with (⟨x, ⟨hx, hx'⟩, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨b, hb, rfl⟩
    · exact ⟨.form x.id, .inl (.inr
        (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hs x hx, hx'⟩, rfl⟩)), by simp [meaning]⟩
    · simp only [Snapshot.unread, List.mem_append, List.mem_map, List.mem_filter] at hk
      rcases hk with (⟨f, ⟨hf, hf'⟩, rfl⟩ | ⟨f, ⟨hf, hf'⟩, rfl⟩) | hk
      · obtain ⟨e, r, pa, o⟩ := f
        cases o <;> simp [Snapshot.File.isSkipped] at hf'
        next w o => exact ⟨.file r pa e o (skipGap w), .inl (.inl
          (List.mem_filterMap.2 ⟨_, hf, rfl⟩)), by simp [meaning, Snapshot.File.gap, Snapshot.File.role?]⟩
      · obtain ⟨e, r, pa, o⟩ := f
        cases o <;> simp [Snapshot.File.isFailed] at hf'
        · exact ⟨.file r pa e _ .failed, .inl (.inl
            (List.mem_filterMap.2 ⟨_, hf, rfl⟩)), by simp [meaning, Snapshot.File.gap, Snapshot.File.role?]⟩
        · exact ⟨.file r pa e _ .refused, .inl (.inl
            (List.mem_filterMap.2 ⟨_, hf, rfl⟩)), by simp [meaning, Snapshot.File.gap, Snapshot.File.role?]⟩
      · split at hk
        · simp at hk
        · next hn =>
          refine ⟨.unnamed (unnamed s), .inr (by simp [unnamed, hn]), ?_⟩
          simpa [meaning] using hk
    · have hb' : b.question = q := by
        have none : ∀ (l : List Rules.Step) c, Rules.reaches S.placed (.question b) l c = false := by
          intro l
          induction l with
          | nil => intro c; rfl
          | cons st l ih => intro c; simp [Rules.reaches, Rules.Gap.stands, ih]
        have : ∀ l, Rules.reachesAt S.placed (.question b) l p = false := by
          intro l; cases l <;> simp [Rules.reachesAt, none]
        simpa [this] using hc
      obtain ⟨c, hc⟩ : ∃ c, b.question = .provider c := by
        simp only [Snapshot.scan, Rules.LeanImport.incomplete, List.mem_flatMap,
          List.mem_map] at hb
        obtain ⟨c, -, w, -, rfl⟩ := hb
        exact ⟨_, rfl⟩
      rw [hc] at hb'
      cases t <;> cases env <;> simp [question] at hq <;> subst hq <;> cases hb'
  · simp at hg

/-- The scan that the rules see: the whole one, or the one that a trace cuts. -/
@[expose] def seen (s : Snapshot) (scopes : Option (List Scope)) : Scan :=
  scopes.elim s.scan (cut · s.scan)

theorem seen_sub {s : Snapshot} {scopes : Option (List Scope)} :
    ∀ p ∈ (seen s scopes).placed, p ∈ s.placed := by
  cases scopes with
  | none => exact fun x h => h
  | some l => exact fun x h => (List.mem_filter.1 h).1

theorem seen_nodup {s : Snapshot} (hs : s.Ok)
    {scopes : Option (List Scope)} : (seen s scopes).WellFormed := by
  cases scopes with
  | none => exact placed_nodup hs
  | some l => exact (List.filter_sublist.map _).nodup (placed_nodup hs)

theorem at_eq {α : Type} {S : Scan} {t : Topic} {env : Option String} {i : Nat} {q : Question}
    {p : Placed} (hq : question t env = some q) (hp : look S.placed i = some p)
    (f : Question → Placed → List α) : at_ S t env i f = f q p := by
  simp [at_, hq, hp]

theorem origins_of {ps : List Placed} (h : (ids ps).Nodup) {c : List Placed}
    (hc : ∀ p ∈ c, p ∈ ps) : ((ids c).filterMap fun i => (look ps i).map (·.origin)) =
      c.map (·.origin) := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    have hp := look_eq_some h (hc p List.mem_cons_self)
    have := ih fun x hx => hc x (List.mem_cons_of_mem _ hx)
    simp only [ids, List.map_cons, List.filterMap_cons, hp, Option.map_some] at this ⊢
    rw [this]

theorem holds_of {v : View} {s : Snapshot} (hs : s.Ok) {env : Option String}
    {scopes : Option (List Scope)} {gs : List Gap} (hg : ∀ g, g ∈ gs ↔ g ∈ gapsOf s)
    {f : Finding} {ev : List Placed} {b : Bool} (h : f.Ok ev gs b) (ha : Agree s ev f.refs)
    (x : FindingExact v s gs (seen s scopes) env f) {q : Question}
    (hq : question f.topic env = some q) {p : Placed}
    (hp : look (seen s scopes).placed f.subject = some p) :
    Holds v s (seen s scopes) f q p := by
  obtain ⟨x1, x2, x3⟩ := x
  rw [at_eq hq hp] at x1 x3
  have hpm := List.mem_of_find?_eq_some hp
  refine ⟨x1, fun w hw d hd hk a => ?_, ?_, h.2.1, fun a m => (h.2.2.2.1 a m).1, ?_, ?_⟩
  · obtain ⟨y, hy, hwy⟩ := mem_witnesses.1 hw
    obtain ⟨-, -, -, has, -⟩ := (h.2.2.2.1 y hy).2.2.2.2 w hwy
    have hc := fun p' m => seen_sub p' (Rules.chain_mem hpm hd p' m)
    have hsup : w.key.support = ids d.chain := by rw [← hk]; rfl
    rw [has, origins, filterMap_look (ha.mono (support_refs hy hwy)), hsup,
      origins_of (placed_nodup hs) hc, List.mem_eraseDups]
    rfl
  · rw [h.1]
    match f.answers.length with
    | 0 => simp [Query.Topic.outcome]
    | 1 => simp [Query.Topic.outcome]
    | n + 2 => simp only [Query.Topic.outcome]; split <;> simp
  · simp only [List.eq_nil_iff_forall_not_mem]
    constructor
    · intro hn g m
      obtain ⟨y, hy, hgy⟩ := gap_listed hq m
      obtain ⟨n, hn', he⟩ := List.mem_iff_getElem.1 ((hg y).2 hy)
      refine hn n ((x3 n).2 (List.mem_map.2 ⟨(y, n), List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩))
      · exact List.mem_zipIdx_iff_getElem?.2 (by simp [← he, hn'])
      · exact List.any_eq_true.2 ⟨g, hgy, List.contains_iff_mem.2 m⟩
    · intro hn n m
      obtain ⟨y, hy, -⟩ := List.mem_map.1 ((x3 n).1 m)
      obtain ⟨g, -, hc⟩ := List.any_eq_true.1 (List.mem_filter.1 hy).2
      exact hn g (List.contains_iff_mem.1 hc)
  · have ht : (f.topic.takesEnv && env.isNone) = false := by
      revert hq; cases f.topic <;> cases env <;> simp [question, Query.Topic.takesEnv]
    rw [← Bool.not_eq_true, hasOpen_iff, List.eq_nil_iff_forall_not_mem]
    simp only [x2, reasonsAt, ht, Bool.false_eq_true, ite_false, at_eq hq hp]
    constructor
    · intro hn u m
      exact hn ⟨_, List.mem_append_right _ (List.mem_map_of_mem m), rfl⟩
    · rintro hn ⟨r, hr, hu⟩
      simp only [List.mem_append] at hr
      rcases hr with ((hr | hr) | hr) | hr
      · split at hr <;> simp_all [Query.Reason.isUnlinked]
      · split at hr <;> simp_all [Query.Reason.isUnlinked]
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hr; cases hu
      · obtain ⟨u, m, -⟩ := List.mem_map.1 hr; exact hn u m

/-- The subject of a support is one that the rules saw. -/
theorem subject_of {v : View} {s : Snapshot} {S : Scan} {env : Option String} {gs : List Gap}
    {f : Finding} (x : FindingExact v s gs S env f) {w : Witness} (hw : w ∈ f.witnesses) :
    ∃ q p, question f.topic env = some q ∧ look S.placed f.subject = some p ∧
      (v.table s).asks q p = true := by
  obtain ⟨a, ha, hwa⟩ := mem_witnesses.1 hw
  obtain ⟨d, hd, -⟩ := List.mem_map.1 ((x.1 (a.value, w.key)).1
    (mem_pairs.2 ⟨a, ha, rfl, List.mem_map_of_mem hwa⟩))
  simp only [at_, List.mem_flatMap, Option.mem_toList] at hd
  obtain ⟨q, hq, p, hp, hd⟩ := hd
  exact ⟨q, p, hq, hp, (Rules.mem_derivations.1 hd).1⟩

theorem Holds.status {v s S f q p} (h : Holds v s S f q p) {ev : List Placed} {gs : List Gap}
    {b : Bool} (o : f.Ok ev gs b) {w : Witness} (hw : w ∈ f.witnesses)
    (hb : Clear (v.table s) S q p → (b = true ↔ ∀ q' ∈ (v.table s).restsOn q, Settled (v.table s) S q' p)) :
    w.status = .confirmed ↔ (∀ a ∈ w.assumes, a.isAI = false) ∧ Supported (v.table s) S q p := by
  obtain ⟨a, ha, hwa⟩ := mem_witnesses.1 hw
  rw [((o.2.2.2.1 a ha).2.2.2.2 w hwa).2.2.2.2, h.one_iff (List.ne_nil_of_mem ha), h.gaps, h.open']
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h5, ⟨h1, h2, h3⟩, (hb ⟨h1, h2, h3⟩).1 h4⟩
  · rintro ⟨h5, h1, h4⟩; exact ⟨h1.1, h1.2.1, h1.2.2, (hb h1).2 h4, h5⟩

theorem BodyExact.dependency {v : View} {s : Snapshot} {req : Request} {gs : List Gap} {b : Body}
    (x : BodyExact v s req gs b) {d : Dependencies}
    (hd : b = .dependencies d ∨ ∃ es, b = .graph d es) {f : Finding} (hf : f ∈ d.findings) :
    FindingExact v s gs s.scan none f ∧ envOf req = none := by
  obtain ⟨_, q, _⟩ := req
  rcases hd with rfl | ⟨es, rfl⟩ <;> cases q <;>
    first | exact ⟨x.2.2.1 f hf, rfl⟩ | exact x.elim

/-- **The status of a dependency is that of the rules.** -/
theorem Right.dependency_status {v : View} {s : Snapshot} {req : Request} {r : Result} (hs : s.Ok)
    (hv : v.Ok s) (h : Right v s req r) {d : Dependencies}
    (hd : r.body = .dependencies d ∨ ∃ es, r.body = .graph d es) {f : Finding} (hf : f ∈ d.findings)
    {w : Witness} (hw : w ∈ f.witnesses) :
    ∃ p, look s.placed f.subject = some p ∧ (w.status = .confirmed ↔
      (∀ a ∈ w.assumes, a.isAI = false) ∧
        Supported (v.table s) s.scan .dependency p) := by
  obtain ⟨⟨o, e, -⟩, ⟨-, -, g⟩, x, m⟩ := h
  have ag := agree_of_result hs o m
  have k := o.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hx, hn⟩ := x.dependency hd hf
  have hr : f.refs ⊆ r.refs := fun i hi => List.mem_append_left _ (by
    rcases hd with hd | ⟨es, hd⟩ <;> rw [hd]
    · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hf, hi⟩)
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hf, hi⟩)))
  have k : d.Ok r.evidence r.coverage.gaps r.request.scopes := by
    rcases hd with hd | ⟨es, hd⟩ <;> rw [hd] at k <;> exact k.1
  obtain ⟨fo, ft, -⟩ := k.2.2 f hf
  obtain ⟨q, p, hq, hp, hask⟩ := subject_of hx hw
  have hq' : q = .dependency := by rw [ft] at hq; simpa [question, eq_comm] using hq
  subst hq'
  refine ⟨p, hp, (holds_of (scopes := none) hs (g) fo (ag.mono hr) hx hq hp).status fo hw
    fun _ => ?_⟩
  have hre : (v.table s).restsOn .dependency = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun q' m => ?_
    simpa [Query.Topic.restsOn] using (hv.rests .dependency none _ rfl ⟨p, hask⟩ q').1 m
  simp [hre]

/-- **The status of an answer of a trace is that of the rules.** -/
theorem Right.trace_status {v : View} {s : Snapshot} {req : Request} {r : Result} (hs : s.Ok)
    (hv : v.Ok s) (h : Right v s req r) {i : Nat} {fs : List Finding}
    (hb : r.body = .trace (.site i fs)) {f : Finding} (hf : f ∈ fs) {w : Witness}
    (hw : w ∈ f.witnesses) :
    ∃ q p, question f.topic (envOf req) = some q ∧ look s.placed i = some p ∧
      (w.status = .confirmed ↔ (∀ a ∈ w.assumes, a.isAI = false) ∧
        Supported (v.table s) (cut req.scopes s.scan) q p) := by
  obtain ⟨⟨o, e, -⟩, ⟨-, -, hgs⟩, x, m⟩ := h
  have ag := agree_of_result hs o m
  have k := o.2.2.2.2.2.2.2.2.2.1
  rw [hb] at x k
  obtain ⟨sn, qu, ss⟩ := req
  cases qu with
  | providers | consumers | explain | graph | impact | path => exact x.elim
  | trace repo path byte env =>
  rw [e] at k
  obtain ⟨-, x⟩ := x
  obtain ⟨-, kt, k⟩ := k
  have hr : ∀ f ∈ fs, Agree s r.evidence f.refs := fun f hf => ag.mono fun i hi => by
    simp only [Result.refs, hb, Query.Body.refs, Query.Trace.refs, List.mem_append,
      List.mem_cons, List.mem_flatMap]
    exact .inl (.inr ⟨f, hf, hi⟩)
  obtain ⟨q, p, hq, hp, hask⟩ := subject_of (x f hf) hw
  have hi := (k f hf).2.1
  rw [hi] at hp
  have hps := seen_sub (scopes := some ss) p (List.mem_of_find?_eq_some hp)
  have hpi : p.id = i := by simpa using List.find?_some hp
  have hold {g : Finding} (hg : g ∈ fs) {q' : Question} (hq' : question g.topic env = some q') :
      Holds v s (seen s (some ss)) g q' p :=
    by
    have hp' : look (seen s (some ss)).placed g.subject = some p := by
      rw [(k g hg).2.1]; exact hp
    exact holds_of (scopes := some ss) hs hgs (k g hg).1 (hr g hg) (x g hg) hq' hp'
  refine ⟨q, p, hq, hpi ▸ look_eq_some (placed_nodup hs) hps, (hold hf hq).status (k f hf).1 hw
    fun hc => ?_⟩
  rw [List.isEmpty_iff, Finding.blockers, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  constructor
  · intro hn q' hq'
    obtain ⟨t', h1, h2, h3, h4⟩ := (hv.rests f.topic env q hq ⟨p, hask⟩ q').1 hq'
    have : t' ∈ fs.map (·.topic) := by
      rw [kt]; revert h1; cases f.topic <;> cases t' <;> decide
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 this
    refine ((hold hg h4).settled_iff h2 h3).1 ?_
    simpa [h1] using hn g hg
  · intro hn g hg hb'
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hb'
    obtain ⟨h1, h2⟩ := hb'
    have open_ {t : Topic} {q' : Question} (ht : g.topic = t) (hq' : question t env = some q')
        (hd : (v.table s).debts q' ⊆ (v.table s).debts q) (hset : g.settled = !g.hasOpen) :
        False := by
      have hu : unlinkedAt (v.table s) (seen s (some ss)).placed q' p = [] := by
        have := hc.2.2
        simp only [unlinkedAt, hask, ite_true, List.flatMap_eq_nil_iff] at this
        unfold unlinkedAt
        split
        · exact List.flatMap_eq_nil_iff.2 fun d hd' => this d (hd hd')
        · rfl
      rw [hset, (hold hg (ht ▸ hq')).open'.2 hu] at h2
      cases h2
    obtain ⟨hd1, hd2⟩ := hv.debts env
    by_cases r1 : g.topic = .registrations
    · refine open_ r1 rfl ?_ (by simp [Finding.settled, r1])
      rw [r1] at h1
      revert h1 hq
      cases f.topic <;> simp only [Query.Topic.restsOn] <;> intro hq h1
      all_goals first
        | (simp at h1; done)
        | (cases hq; exact hd1)
        | exact hd1.trans (hd2 q hq)
    · by_cases r2 : g.topic = .definitions
      · refine open_ r2 rfl ?_ (by simp [Finding.settled, r2])
        rw [r2] at h1
        revert h1 hq
        cases f.topic <;> simp only [Query.Topic.restsOn] <;> intro hq h1
        all_goals first
          | (simp at h1; done)
          | exact hd2 q hq
      · obtain ⟨q', hq'⟩ : ∃ q', question g.topic env = some q' := by
          revert h1 hq
          cases f.topic <;> cases g.topic <;> cases env <;>
            simp [question, Query.Topic.restsOn]
        have := ((hold hg hq').settled_iff r1 r2).2
          (hn q' ((hv.rests f.topic env q hq ⟨p, hask⟩ q').2 ⟨_, h1, r1, r2, hq'⟩))
        rw [this] at h2
        cases h2

/-! ## Edges -/

/-- The edge that `RepoEdge.Ok` fixes for a support is the one that the rules draw from its chain. -/
theorem edge_of_support {s : Snapshot} (hs : s.Ok) {T : Rules.Table} (hT : T.Ok) {ev : List Placed}
    {f : Finding} {a : Query.Answer} (ha : a ∈ f.answers) {w : Witness} (hw : w ∈ a.witnesses)
    (ag : Agree s ev f.refs) {p : Placed} (hp : look s.placed f.subject = some p)
    {x : Rules.Derivation} (hx : x ∈ derivations T s.placed .dependency p) (hv : x.value = a.value)
    (hk : x.key = w.key) {e : Query.RepoEdge} (h : e.Ok ev f a.value w) :
    ∃ e', Rules.edgeOf s.placed ⟨x.key, x.value, [], .inferred⟩ = some e' ∧
      e'.repoKey = e.toRepoKey ∧ e'.key = e.key ∧ e'.through = e.through := by
  have wf : s.scan.WellFormed := Snapshot.scan_wellFormed hs
  have hpm := List.mem_of_find?_eq_some hp
  obtain ⟨e', he', b1, b2, b3, b4, q, hq, b5, b6⟩ :=
    Rules.edgeOf_derivation (S := s.scan) hT wf hpm hx (a := ⟨x.key, x.value, [], .inferred⟩) rfl
  have b7 : e'.through = x.chain.tail.dropLast.map (·.repo) := by
    have hc := Rules.chainOf_derivation (S := s.scan) wf hpm hx
    have he := he'
    simp only [Rules.edgeOf, hc, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at he
    obtain ⟨-, -, -, -, -, -, rfl⟩ := he
    rfl
  refine ⟨e', he', ?_⟩
  obtain ⟨a1, ⟨p', hp', a2, a3, a4⟩, ⟨i, hi, q', hq', a5⟩, a6⟩ := h
  rw [ag _ (by simp [Finding.refs]), hp] at hp'
  cases hp'
  have hj : a.value = .occurrence q.id := hv.symm.trans b6
  have hqr : q.id ∈ f.refs := by
    simp only [Finding.refs, List.mem_cons, List.mem_append, List.mem_flatMap]
    exact .inl (.inr ⟨a, ha, .inl (by rw [hj]; exact List.mem_singleton_self _)⟩)
  rw [hj] at hi
  obtain rfl : i = q.id := List.mem_singleton.1 hi
  rw [ag _ hqr, look_eq_some (placed_nodup hs) hq] at hq'
  cases hq'
  have hsup : w.key.support = ids x.chain := by rw [← hk]; rfl
  have hin : w.key.support.tail.dropLast ⊆ f.refs := fun i hi =>
    support_refs ha hw (List.mem_of_mem_tail (List.dropLast_subset _ hi))
  have hth : e.through = x.chain.tail.dropLast.map (·.repo) := by
    rw [a6, filterMap_look (ag.mono hin), hsup]
    have hc : ∀ y ∈ x.chain.tail.dropLast, y ∈ s.placed := fun y hy =>
      Rules.chain_mem hpm hx y (List.mem_of_mem_tail (List.dropLast_subset _ hy))
    rw [show (ids x.chain).tail.dropLast = ids x.chain.tail.dropLast by
      simp [ids, List.map_tail, List.map_dropLast]]
    generalize x.chain.tail.dropLast = c at hc
    induction c with
    | nil => rfl
    | cons y c ih =>
      have := ih fun z hz => hc z (List.mem_cons_of_mem _ hz)
      simp only [ids, List.map_cons, List.filterMap_cons,
        look_eq_some (placed_nodup hs) (hc y List.mem_cons_self), Option.map_some] at this ⊢
      rw [this]
  refine ⟨?_, b1.trans (hk.trans a1.symm), b7.trans hth.symm⟩
  have hid := Option.some.inj (b3.trans a3.symm)
  obtain ⟨⟨_, _, _, _⟩, _, _, _, _⟩ := e'
  obtain ⟨⟨_, _, _, _⟩, _, _⟩ := e
  simp_all

/-- **The edges of a graph are those of the rules**, for the references in the scopes asked about. -/
theorem Right.edges {v : View} {s : Snapshot} {req : Request} {r : Result} (hs : s.Ok) (hv : v.Ok s)
    (h : Right v s req r) {d : Dependencies} {es : List Query.RepoEdge} (hb : r.body = .graph d es)
    (k : RepoKey) (key : Rules.Key) (through : List String) :
    (∃ e ∈ es, e.toRepoKey = k ∧ e.key = key ∧ e.through = through) ↔
      ∃ p ∈ s.placed, req.scopes.contains p.scope = true ∧
        ∃ x ∈ derivations (v.table s) s.placed .dependency p,
          ∃ e, Rules.edgeOf s.placed ⟨x.key, x.value, [], .inferred⟩ = some e ∧ e.repoKey = k ∧
            e.key = key ∧ e.through = through := by
  obtain ⟨⟨o, e, -⟩, -, x, m⟩ := h
  have ag := agree_of_result hs o m
  have kb := o.2.2.2.2.2.2.2.2.2.1
  rw [hb] at x kb
  obtain ⟨sn, qu, ss⟩ := req
  cases qu with
  | providers | consumers | explain | trace | impact | path => exact x.elim
  | graph =>
  rw [e] at kb
  obtain ⟨kd, -, -, -, hl, hz⟩ := kb
  obtain ⟨-, x2, x3, -⟩ := x
  have agf {f : Finding} (hf : f ∈ d.findings) : Agree s r.evidence f.refs := ag.mono fun i hi => by
    rw [Result.refs, hb]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hf, hi⟩)))
  have at' {n : Nat} (h1 : n < d.supports.length) (h2 : n < es.length) :
      es[n].Ok r.evidence d.supports[n].1 d.supports[n].2.1 d.supports[n].2.2 := by
    have := hz _ (List.getElem_mem (l := d.supports.zip es) (n := n) (by simp; omega))
    rwa [List.getElem_zip] at this
  constructor
  · rintro ⟨e, he, rfl, rfl, rfl⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 he
    have ok := at' (hl ▸ hn) hn
    have hm := List.getElem_mem (hl ▸ hn : n < d.supports.length)
    revert ok hm
    generalize d.supports[n] = y
    intro ok hm
    simp only [Dependencies.supports, List.mem_flatMap, List.mem_map] at hm
    obtain ⟨f, hf, a, ha, w, hw, rfl⟩ := hm
    obtain ⟨-, ft, -, p, hp, hsc⟩ := kd.2.2 f hf
    have hp : look s.placed f.subject = some p := by
      rw [← agf hf _ (by simp [Finding.refs])]; exact hp
    have hx := ((x3 f hf).1 (a.value, w.key)).1
      (mem_pairs.2 ⟨a, ha, rfl, List.mem_map_of_mem hw⟩)
    rw [ft, at_eq (q := .dependency) rfl hp] at hx
    obtain ⟨y, hy, he⟩ := List.mem_map.1 hx
    obtain ⟨hv', hk⟩ := Prod.mk.inj he
    exact ⟨p, List.mem_of_find?_eq_some hp, List.contains_iff_mem.2 hsc, y, hy,
      edge_of_support hs hv.table ha hw (agf hf) hp hy hv' hk ok⟩
  · rintro ⟨p, hp, hsc, y, hy, e', he', rfl, rfl, rfl⟩
    have : p.id ∈ d.findings.map (·.subject) := by
      rw [x2]
      exact List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_filter.2 ⟨hp, by
        simp only [(Rules.mem_derivations.1 hy).1, hsc, Bool.and_self]⟩, rfl⟩)
    obtain ⟨f, hf, hfs⟩ := List.mem_map.1 this
    have hlp : look s.placed f.subject = some p := hfs ▸ look_eq_some (placed_nodup hs) hp
    have hx := (x3 f hf).1 (y.value, y.key)
    rw [(kd.2.2 f hf).2.1, at_eq (q := .dependency) rfl hlp] at hx
    obtain ⟨a, ha, hv', hk⟩ := mem_pairs.1 (hx.2 (List.mem_map_of_mem hy))
    obtain ⟨w, hw, hk⟩ := List.mem_map.1 hk
    obtain ⟨n, hn, hs'⟩ := List.mem_iff_getElem.1 (show (f, a.value, w) ∈ d.supports from
      List.mem_flatMap.2 ⟨f, hf, List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hw⟩⟩)
    have ok := at' hn (hl ▸ hn)
    rw [hs'] at ok
    obtain ⟨e'', h1, h2, h3, h4⟩ :=
      edge_of_support hs hv.table ha hw (agf hf) hlp hy hv'.symm hk.symm ok
    rw [he'] at h1
    cases h1
    exact ⟨_, List.getElem_mem (hl ▸ hn), h2.symm, h3.symm, h4.symm⟩

end Mitos.Respond
