module

public import Mitos.Proofs.Respond.Body
public import Mitos.Proofs.Respond.Fits

@[expose] public section

/-! The response to a query meets `Mitos.Respond.Correct`. -/

namespace Mitos.Proofs.Respond

open Mitos.Impl.Respond
open Mitos.Query (Gap Body Finding look Result Increasing Sized)
open Mitos.Respond (View Takes Agree Covered cut look_eq_some placed_nodup gapsOf RespondRefuses RespondOk
  RespondCoverage RespondAnswers RespondFits)
open Mitos.Rules (Scan ids)
open Run (Placed)

variable {v : View} {s : Snapshot}

/-! ## The gaps -/

theorem mem_gaps (g : Gap) : g ∈ sortBy Gap.order (gapsOf s) ↔ g ∈ gapsOf s := by
  refine mem_sortBy fun a ha b hb he => ?_
  have hr := gap_order_eq he
  have hu : ∀ n, .unnamed n ∈ gapsOf s → n = Mitos.Respond.unnamed s := fun n hn => by
    simp only [gapsOf, List.mem_append, List.mem_map, List.mem_filterMap] at hn
    rcases hn with (⟨f, -, hf⟩ | ⟨x, -, hx⟩) | hn
    · unfold Mitos.Respond.fileGap at hf
      split at hf <;> cases hf
    · cases hx
    · split at hn
      · cases hn
      · simpa using hn
  cases a with
  | file r p e o w =>
    cases b <;> simp [gapRank] at hr
    next r' p' e' o' w' =>
      obtain ⟨⟨rfl, rfl, he⟩, hw⟩ := hr
      obtain ⟨rfl, rfl⟩ := fileRank_inj hw
      cases e <;> cases e' <;> simp_all
  | form i => cases b <;> simp_all [gapRank]
  | question t e w => have := no_question (fun _ h => h) _ ha; cases this
  | unnamed n =>
    cases b <;> simp [gapRank] at hr
    next m => rw [hu n ha, hu m hb]

/-! ## The observations -/

/-- An observation of the scan is an entry of a file record. -/
theorem mem_placed (hs : s.Ok) {p : Placed} (hp : p ∈ s.placed) :
    Sized p ∧ ∃ f ∈ s.files, ∃ e ∈ f.found, p.id = e.id ∧ p.obs = e.obs := by
  obtain ⟨f, hf, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨-, -, -, hx⟩ := hs.files f hf
  obtain ⟨x, repo, path, o⟩ := f
  unfold Snapshot.File.placed at hp
  split at hp
  · next x role blob es h1 h2 =>
    cases h1; cases h2
    split at hp
    · next ts r ht hr =>
      obtain ⟨e, he, hp⟩ := List.mem_filterMap.1 hp
      obtain ⟨hc, hl⟩ := ((hx x rfl).2 ts ht).1 e he
      have hok : TypesOk ts := by
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ht
        exact hs.types y (List.mem_of_find?_eq_some hy)
      obtain ⟨t, sh, g, hd, -, hg, -, hsite⟩ := site_of_conforms hok hc
      simp only [Snapshot.Entry.place, hd, hsite, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, Option.some.injEq] at hp
      subst hp
      exact ⟨⟨List.mem_map_of_mem hg, hl⟩, _, hf, e, he, rfl, rfl⟩
    · cases hp
  · cases hp

theorem ids_lt (hs : s.Ok) {i : Nat} (hi : i ∈ ids s.placed) : i < s.entries.length := by
  rw [show ids s.placed = _ from Snapshot.placed_ids hs] at hi
  exact List.mem_range.1 hi

/-! ## The result -/

/-- The evidence is exactly what the result names. -/
theorem look_filter {ps : List Placed} (k : Placed → Bool) {i : Nat}
    (h : ∀ p ∈ ps, p.id = i → k p = true) : look (ps.filter k) i = look ps i := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ih := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [look] at ih ⊢
    by_cases hi : p.id = i
    · simp [h p List.mem_cons_self hi, hi]
    · by_cases hk : k p = true <;> simp [hk, hi, ih]

theorem not_imports {v : View} {s : Snapshot} {req : Query.Request} {G : List Query.Gap} {x : Query.Imports} :
    ¬ Mitos.Respond.BodyExact v s req G (.imports x) := by
  obtain ⟨_, q, _⟩ := req
  cases q <;> exact id

/-- What `assemble` gives, without the set that finds the evidence. -/
structure Assembled (s : Snapshot) (req : Query.Request) (b : List Gap → Body) (r : Result) : Prop where
  request : r.request = req
  body : r.body = b r.coverage.gaps
  read : r.coverage.read = s.files.countP fun f => f.outcome matches .read ..
  excluded : r.coverage.excluded = s.files.countP fun f => f.outcome matches .excluded _
  gaps : r.coverage.gaps = sortBy Gap.order (gapsOf s)
  evidence : r.evidence = s.placed.filter fun p => r.refs.contains p.id
  diagnostics : r.diagnostics = []

theorem assembled (s : Snapshot) (req : Query.Request) (b : List Gap → Body) :
    Assembled s req b (assemble s s.scan (sortBy Gap.order (gapsBy s s.scan.placed)) req
      (b (sortBy Gap.order (gapsBy s s.scan.placed)))) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  refine List.filter_congr fun p _ => ?_
  rw [Std.TreeSet.contains_ofList]
  rfl

/-- What `respond` gives when it gives a result. -/
abbrev Answered (v : View) (s : Snapshot) (req : Query.Request) : Result → Prop :=
  Assembled s req fun gs => body (v.table s) (v.clients s) s s.scan gs req

theorem answered (req : Query.Request) : Answered v s req (answer (v.table s) (v.clients s) s req) := assembled s req _

variable {req : Query.Request} {r : Result} {b : List Gap → Body}

theorem Assembled.mem_gaps (h : Assembled s req b r) (g : Gap) :
    g ∈ r.coverage.gaps ↔ g ∈ gapsOf s := by rw [h.gaps]; exact Respond.mem_gaps g

theorem Answered.right (h : Answered v s req r) (hs : s.Ok) (hv : v.Ok s)
    (hq : req.query.aboutImports = false) : BodyRight v s r.coverage.gaps req r.body :=
  h.body ▸ body_right hs hv (fun g hg => (h.mem_gaps g).1 hg) req hq

theorem Assembled.sub (h : Assembled s req b r) : ∀ p ∈ r.evidence, p ∈ s.placed := by
  rw [h.evidence]; exact fun p hp => (List.mem_filter.1 hp).1

theorem Assembled.refs (h : Assembled s req b r) (hb : BodyOk s r.coverage.gaps req r.body) :
    r.refs ⊆ ids s.placed := by
  intro i hi
  rcases List.mem_append.1 hi with hi | hi
  · exact hb.refs hi
  · obtain ⟨g, hg, hi⟩ := List.mem_flatMap.1 hi
    have hg := (h.mem_gaps g).1 hg
    cases g <;> simp only [Query.Gap.refs, List.mem_singleton, List.not_mem_nil] at hi
    subst hi
    simp only [gapsOf, List.mem_append, List.mem_map, List.mem_filterMap, List.mem_filter] at hg
    rcases hg with (⟨f, -, hf⟩ | ⟨x, hx, he⟩) | hg
    · unfold Mitos.Respond.fileGap at hf
      split at hf <;> cases hf
    · cases he; exact List.mem_map_of_mem hx.1
    · split at hg <;> simp at hg

theorem Assembled.agree (h : Assembled s req b r) : Agree s r.evidence r.refs := by
  intro i hi
  rw [h.evidence]
  exact look_filter _ fun p _ he => List.contains_iff_mem.2 (he ▸ hi)

theorem Assembled.ok (h : Assembled s req b r) (hs : s.Ok) (hb : BodyOk s r.coverage.gaps req r.body)
    (hq : req.Ok) : r.Ok := by
  refine ⟨h.request ▸ hq, ?_, fun p hp => (mem_placed hs (h.sub p hp)).1, fun i hi => ?_,
    fun i hi => ?_, ?_, fun g hg => ?_, fun p hp => ?_, fun p hp hg hm => ?_, ?_, ?_⟩
  · rw [h.evidence]; exact ids_increasing hs _
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (h.refs hb hi)
    rw [h.evidence]
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨hp, List.contains_iff_mem.2 hi⟩)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
    rw [h.evidence] at hp
    exact List.contains_iff_mem.1 (List.mem_filter.1 hp).2
  · rw [h.gaps]; exact sortBy_increasing _
  · have := no_question (fun _ h => h) g ((h.mem_gaps g).1 hg)
    cases g <;> first | exact trivial | cases this
  · have hp := h.sub p hp
    rw [h.mem_gaps]
    simp only [gapsOf, List.mem_append, List.mem_map, List.mem_filterMap, List.mem_filter]
    constructor
    · exact fun hg => .inl (.inr ⟨p, ⟨hp, hg⟩, rfl⟩)
    · rintro ((⟨f, -, hf⟩ | ⟨x, hx, he⟩) | hg)
      · unfold Mitos.Respond.fileGap at hf
        split at hf <;> cases hf
      · have he : x.id = p.id := by simpa using he
        exact List.inj_on_of_nodup_map (placed_nodup hs) hx.1 hp he ▸ hx.2
      · split at hg <;> simp at hg
  · obtain ⟨y, hy, he, hn⟩ := hb.premises _ hm
    cases List.inj_on_of_nodup_map (placed_nodup hs) hy (h.sub p hp) he
    rw [hg] at hn; cases hn
  · rw [h.request]
    exact hb.ok _ h.sub (Mitos.Respond.Agree.mono h.agree (List.subset_append_left _ _))
      (Mitos.Respond.Agree.mono h.agree (List.subset_append_right _ _))
  · simp [h.diagnostics]

/-! ## Its numbers -/

theorem positions_lt {ev : List Placed} {gs : List Gap} {b : Body} (h : b.Ok ev gs req) :
    ∀ n ∈ positions b, n < gs.length := by
  have file : ∀ (repo path : String), ∀ n ∈ Query.fileGaps ev gs repo path, n < gs.length := by
    intro repo path n hn
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
    simpa using List.snd_lt_of_mem_zipIdx (List.mem_filter.1 hg).1
  have deps {d : Query.Dependencies} (h : d.Ok ev gs req.scopes) :
      ∀ n ∈ d.findings.flatMap (·.gaps), n < gs.length := fun n hn => by
    obtain ⟨f, hf, hn⟩ := List.mem_flatMap.1 hn
    exact (h.2.2 f hf).1.2.2.2.2.2.2.2.2.2.2.1 n hn
  cases b with
  | trace t =>
    obtain ⟨_, q, scopes⟩ := req
    cases q with
    | trace repo path byte env =>
      cases t with
      | noFile gs' xs | noSite gs' xs cs => intro n hn; exact file _ _ n (h.1 ▸ hn)
      | choose is => intro n hn; cases hn
      | site i fs =>
        intro n hn
        obtain ⟨f, hf, hn⟩ := List.mem_flatMap.1 hn
        exact (h.2.2 f hf).1.2.2.2.2.2.2.2.2.2.2.1 n hn
    | _ => exact h.elim
  | dependencies d => exact deps h.1
  | graph d es => exact deps h.1
  | imports x => intro n hn; cases hn

theorem unlisted_le (hs : s.Ok) {gs : List Gap} {b : Body}
    (h : Mitos.Respond.BodyExact v s req gs b) : unlisted b ≤ s.entries.length := by
  have hl : s.placed.length = s.entries.length := by
    simpa using congrArg List.length (Snapshot.placed_ids hs)
  have deps {a l c : Placed → Bool} {d : Query.Dependencies}
      (h : Mitos.Respond.DependsExact v s req gs a l c d) : d.unlisted ≤ s.entries.length := by
    rw [h.2.2.2, ← hl]
    exact Nat.le_trans List.countP_le_length (List.length_filter_le _ _)
  obtain ⟨_, q, _⟩ := req
  cases b with
  | trace t | imports x => exact Nat.zero_le _
  | dependencies d | graph d es => cases q <;> first | exact deps h | exact h.elim

theorem increasing_nodup {gs : List Gap} (h : Increasing Gap.order gs) : gs.Nodup :=
  List.nodup_iff_pairwise_ne.2 (h.imp fun {a b} hab he => by
    subst he; exact Mitos.Respond.gap_asymm _ _ hab hab)

theorem Answered.fits (h : Answered v s req r) (hs : s.Ok) (hv : v.Ok s) (hq : Takes req)
    (hf : s.Fits) (hu : Mitos.Respond.unnamed s ≤ Query.maxNumber)
    (hg : (gapsOf s).length ≤ Query.maxNumber) : (Query.Response.result r).Fits := by
  have hr := h.right hs hv hq.2
  have hok := h.ok hs hr.bodyOk hq.1
  have num := Snapshot.fits_iff.1 hf
  have manifest : ∀ n ∈ (Snapshot.jManifest s).numbers, n ≤ Query.maxNumber :=
    num _ List.mem_cons_self
  have man := small_obj.1 (show Small (Snapshot.jManifest s) from manifest)
  have hfiles : s.files.length ≤ Query.maxNumber :=
    small_num.1 (man ("files", .num s.files.length) (by simp))
  have hent : s.entries.length ≤ Query.maxNumber :=
    small_num.1 (man ("entries", .num s.entries.length) (by simp))
  have low : Low r.refs := fun i hi => Nat.le_trans (Nat.le_of_lt (ids_lt hs (h.refs hr.bodyOk hi))) hent
  have hlen : r.coverage.gaps.length ≤ Query.maxNumber := by
    refine Nat.le_trans ?_ hg
    refine List.Nodup.length_le_of_subset (increasing_nodup (h.gaps ▸ sortBy_increasing _)) ?_
    exact fun g hg => (h.mem_gaps g).1 hg
  have hb : Small (Query.jBody r.body) := small_body
    (fun x e => not_imports (e ▸ hr.exact))
    (fun i hi => low i (List.mem_append_left _ hi))
    (fun n hn => Nat.le_trans (Nat.le_of_lt (positions_lt hok.2.2.2.2.2.2.2.2.2.1 n hn)) hlen)
    (Nat.le_trans (unlisted_le hs hr.exact) hent)
  have hc : Small (Query.jCoverage r.coverage) := by
    have h1 : Small (.arr (r.coverage.gaps.map Query.jGap)) := small_map fun g hg =>
      small_gap (fun i hi => low i (List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, hi⟩)))
        fun n hn => by
          subst hn
          have := (h.mem_gaps _).1 hg
          simp only [gapsOf, List.mem_append, List.mem_map, List.mem_filterMap] at this
          rcases this with (⟨f, -, hf⟩ | ⟨x, -, hx⟩) | hn
          · unfold Mitos.Respond.fileGap at hf
            split at hf <;> cases hf
          · cases hx
          · split at hn
            · cases hn
            · cases List.mem_singleton.1 hn; exact hu
    have h2 : r.coverage.read ≤ Query.maxNumber := by
      rw [h.read]; exact Nat.le_trans List.countP_le_length hfiles
    have h3 : r.coverage.excluded ≤ Query.maxNumber := by
      rw [h.excluded]; exact Nat.le_trans List.countP_le_length hfiles
    refine small_obj.2 ?_
    simp [small_num, h1, h2, h3]
  have he : Small (.arr (r.evidence.map Query.jPlaced)) := small_map fun p hp => by
    obtain ⟨hz, f, hf', e, he, hi, ho⟩ := mem_placed hs (h.sub p hp)
    refine small_placed (Nat.le_trans (Nat.le_of_lt (ids_lt hs (List.mem_map_of_mem (h.sub p hp)))) hent) hz.1 ?_
    have hsm : Small (Snapshot.jFile f) := num _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map_of_mem hf')))
    have hes : Small (.arr (f.found.map Snapshot.jEntry)) := by
      obtain ⟨x, repo, path, o⟩ := f
      cases o with
      | read role blob es =>
        exact small_obj.1 hsm ("found", .arr (es.map Snapshot.jEntry))
          (by simp [Snapshot.outcomeFields])
      | _ => simp [Snapshot.File.found] at he
    have hem := small_obj.1 (small_arr.1 hes _ (List.mem_map_of_mem he))
      ("fields", .arr (e.obs.fields.map Snapshot.jField)) (by simp)
    intro g hg
    rw [ho] at hg
    have hgm := small_obj.1 (small_arr.1 hem _ (List.mem_map_of_mem hg))
    exact ⟨small_num.1 (hgm ("start", .num g.span.start) (by simp)),
      small_num.1 (hgm ("len", .num g.span.len) (by simp))⟩
  have hr := small_request (h.request.symm ▸ hq.1 : r.request.Ok)
  rw [Query.Response.fits_iff]
  show Small (Query.encode (.result r))
  have hall : Small (Query.jResult r) := by
    refine small_obj.2 ?_
    simp only [h.diagnostics, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hr, small_str _, hb, hc, he, small_arr.2 (by simp)]
  refine small_obj.2 ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl)
  exacts [small_num.2 (by decide), hall]

/-! ## The statements -/

theorem missing_nil : missing v s = [] ↔ Covered v s := by
  simp only [missing, List.filter_eq_nil_iff, Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true,
    beq_iff_eq, Covered]

/-- The three ends of `respond`. -/
theorem respond_cases (v : View) (s : Snapshot) (req : Query.Request) :
    (¬ Takes req ∧ ∃ m, respond v s req = .error ⟨.invalidRequest, m⟩) ∨
    (Takes req ∧ ¬ Covered v s ∧ ∃ m, respond v s req = .error ⟨.incompleteScan, m⟩) ∨
    (Takes req ∧ Covered v s ∧ respond v s req = .result (answer (v.table s) (v.clients s) s req)) := by
  unfold respond
  by_cases hq : Takes req
  · rw [ite_eq_right (not_not.2 hq)]
    cases hm : missing v s with
    | nil => exact .inr (.inr ⟨hq, missing_nil.1 hm, rfl⟩)
    | cons t ts =>
      exact .inr (.inl ⟨hq, fun hc => (by simp [missing_nil.2 hc] at hm), _, rfl⟩)
  · rw [ite_eq_left hq]
    exact .inl ⟨hq, _, rfl⟩

theorem respond_refuses : RespondRefuses respond := by
  intro v s req _ _
  rcases respond_cases v s req with ⟨h, m, e⟩ | ⟨h, hc, m, e⟩ | ⟨h, hc, e⟩ <;> rw [e] <;>
    simp [*]

theorem result_of {v : View} {s : Snapshot} {req : Query.Request} {r : Result}
    (h : respond v s req = .result r) : Takes req ∧ Answered v s req r := by
  rcases respond_cases v s req with ⟨-, m, e⟩ | ⟨-, -, m, e⟩ | ⟨hq, -, e⟩ <;> rw [e] at h <;> cases h
  exact ⟨hq, answered req⟩

theorem respond_ok : RespondOk respond := fun _ _ _ hs hv _ h =>
  have ⟨hq, ha⟩ := result_of h
  ⟨ha.ok hs (ha.right hs hv hq.2).bodyOk hq.1, ha.request, ha.diagnostics⟩

theorem respond_coverage : RespondCoverage respond := fun _ _ _ _ _ _ h =>
  have ⟨_, ha⟩ := result_of h
  ⟨ha.read, ha.excluded, ha.mem_gaps⟩

theorem respond_answers : RespondAnswers respond := fun _ _ _ hs hv _ h =>
  have ⟨hq, ha⟩ := result_of h
  ⟨(ha.right hs hv hq.2).exact, ha.sub⟩

theorem respond_fits : RespondFits respond := fun _ _ _ hs hv _ h hf hu hg =>
  have ⟨hq, ha⟩ := result_of h
  ha.fits hs hv hq hf hu hg

end Mitos.Proofs.Respond

namespace Mitos.Proofs

theorem respond_correct : Mitos.Respond.Correct ⟨Impl.Respond.respond⟩
  | .respond_refuses  => Respond.respond_refuses
  | .respond_ok       => Respond.respond_ok
  | .respond_coverage => Respond.respond_coverage
  | .respond_answers  => Respond.respond_answers
  | .respond_fits     => Respond.respond_fits

end Mitos.Proofs
