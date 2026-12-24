module

public import Mitos.Proofs.Respond.Said
public import Mitos.Proofs.Respond.Sort

@[expose] public section

/-! One finding: what `draft` and `finish` make of the rules' answers is well formed and exact. -/

namespace Mitos.Proofs.Respond

open Mitos.Impl.Respond
open Mitos.Query (Topic Gap Reason EnvName Finding Witness Answer look origins Increasing)
open Mitos.Respond (View at_ Agree Gives question reasonsAt known sorted envOf? FindingExact meaning
  mem_sorted sorted_increasing look_eq_some)
open Mitos.Rules (Table Scan Value Derivation ids derivations stopsAt unlinkedAt gapsAt)
open Run (Placed)

/-! ## Chains hold supported observations alone -/

theorem extend_clean {ps : List Placed} {steps : List Rules.Step} {c d : List Placed}
    (h : d ∈ Rules.extend ps steps c) : ∃ e, d = c ++ e ∧ ∀ p ∈ e, p ∈ ps ∧ p.gap = false := by
  induction steps generalizing c with
  | nil => exact ⟨[], by simpa [Rules.extend] using h, by simp⟩
  | cons st rest ih =>
    simp only [Rules.extend, List.mem_flatMap, List.mem_filter] at h
    obtain ⟨p, ⟨hp, ht⟩, h⟩ := h
    obtain ⟨e, rfl, he⟩ := ih h
    have hg : p.gap = false := by
      simp only [Rules.Step.takes, Bool.and_eq_true, Bool.not_eq_true'] at ht
      exact ht.1.1.1.1
    exact ⟨p :: e, by simp, by simpa [hp, hg] using he⟩

theorem stuck_clean {ps : List Placed} {steps : List Rules.Step} {c : List Placed}
    {x : List Placed × List String} (h : x ∈ Rules.stuck ps steps c) :
    ∃ e, x.1 = c ++ e ∧ ∀ p ∈ e, p ∈ ps ∧ p.gap = false := by
  induction steps generalizing c with
  | nil => simp [Rules.stuck] at h
  | cons st rest ih =>
    have hm : ∀ p ∈ ps.filter (st.takes c), p ∈ ps ∧ p.gap = false := fun p hp => by
      obtain ⟨hp, ht⟩ := List.mem_filter.1 hp
      simp only [Rules.Step.takes, Bool.and_eq_true, Bool.not_eq_true'] at ht
      exact ⟨hp, ht.1.1.1.1⟩
    simp only [Rules.stuck] at h
    revert h hm
    generalize ps.filter (st.takes c) = qs
    intro h hm
    cases qs with
    | nil => simp only [List.mem_singleton] at h; exact ⟨[], by simp [h], by simp⟩
    | cons q qs =>
      obtain ⟨p, hp, h⟩ := List.mem_flatMap.1 h
      obtain ⟨e, he, hc⟩ := ih h
      exact ⟨p :: e, by simp [he], by simpa [hm p hp] using hc⟩

/-- The support starts at `p`, and each of its ids is one of a supported observation of the scan. -/
def Clean (S : Scan) (p : Placed) (is : List Nat) : Prop :=
  is.head? = some p.id ∧ ∀ i ∈ is, ∃ x ∈ S.placed, x.id = i ∧ x.gap = false

theorem clean_of {S : Scan} {p : Placed} (hp : p ∈ S.placed) (hg : p.gap = false)
    {c e : List Placed} (hc : c = [p] ++ e) (he : ∀ x ∈ e, x ∈ S.placed ∧ x.gap = false) :
    Clean S p (ids c) := by
  subst hc
  refine ⟨rfl, fun i hi => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
  rcases List.mem_append.1 hx with hx | hx
  · rw [List.mem_singleton.1 hx]; exact ⟨p, hp, rfl, hg⟩
  · exact ⟨x, (he x hx).1, rfl, (he x hx).2⟩

theorem clean_chain {S : Scan} {p : Placed} (hp : p ∈ S.placed) (hg : p.gap = false)
    {steps : List Rules.Step} {c : List Placed} (h : c ∈ Rules.chainsAt S.placed steps p) :
    Clean S p (ids c) := by
  cases steps with
  | nil => simp [Rules.chainsAt] at h
  | cons st rest =>
    simp only [Rules.chainsAt] at h
    split at h
    · obtain ⟨e, he, hc⟩ := extend_clean h; exact clean_of hp hg he hc
    · simp at h

theorem clean_stuck {S : Scan} {p : Placed} (hp : p ∈ S.placed) (hg : p.gap = false)
    {steps : List Rules.Step} {x : List Placed × List String}
    (h : x ∈ Rules.stuckAt S.placed steps p) : Clean S p (ids x.1) := by
  cases steps with
  | nil => simp [Rules.stuckAt] at h
  | cons st rest =>
    simp only [Rules.stuckAt] at h
    split at h
    · obtain ⟨e, he, hc⟩ := stuck_clean h; exact clean_of hp hg he hc
    · simp at h

/-! ## What is said of a question -/

/-- The scan that the rules see, for a well-formed snapshot and a view that meets what it owes. -/
structure Seen (v : View) (s : Snapshot) (S : Scan) (G : List Gap) : Prop where
  snapshot : s.Ok
  view     : v.Ok s
  scan     : S.WellFormed
  sub      : ∀ x ∈ S.placed, x ∈ s.placed
  gaps     : ∀ g ∈ G, g ∈ Mitos.Respond.gapsOf s

/-- `x` is what the rules say of `t` at `p`. -/
structure Says (v : View) (s : Snapshot) (S : Scan) (G : List Gap) (t : Topic) (env : Option String)
    (p : Placed) (x : Said) : Prop where
  derivations : x.derivations = at_ S t env p.id (derivations (v.table s) S.placed)
  stops       : x.stops = at_ S t env p.id (stopsAt (v.table s) S.placed)
  unlinked    : x.unlinked = at_ S t env p.id (unlinkedAt (v.table s) S.placed)
  gaps        : x.gaps = (G.zipIdx.filter fun g => (meaning s g.1).any
    (at_ S t env p.id (gapsAt (v.table s) S)).contains).map (·.2)

/-- The scan can be cut, and then the rules say nothing of an observation that it lacks. -/
theorem Seen.look {v : View} {s : Snapshot} {S : Scan} {G : List Gap} (h : Seen v s S G) {p : Placed}
    (hp : p ∈ s.placed) (hn : p ∉ S.placed) : look S.placed p.id = none := by
  refine List.find?_eq_none.2 fun y hy he => hn ?_
  exact List.inj_on_of_nodup_map (Mitos.Respond.placed_nodup h.snapshot) (h.sub y hy) hp
    (by simpa using he) ▸ hy

theorem Seen.mem_at {v : View} {s : Snapshot} {S : Scan} {G : List Gap} (h : Seen v s S G)
    {α : Type} {t : Topic} {env : Option String} {p : Placed} (hp : p ∈ s.placed)
    {f : Rules.Question → Placed → List α} {a : α} :
    a ∈ at_ S t env p.id f ↔ p ∈ S.placed ∧ ∃ q ∈ question t env, a ∈ f q p := by
  by_cases hm : p ∈ S.placed
  · simp [at_, look_eq_some h.scan hm, hm]
  · simp [at_, h.look hp hm, hm]

section
variable {v : View} {s : Snapshot} {S : Scan} {G : List Gap} {t : Topic} {env : Option String}
  {p : Placed} {x : Said} {ks : List EnvName}

/-- A question that something is said of is one that the table asks, so its subject is supported. -/
theorem Seen.clean (h : Seen v s S G) (hp : p ∈ S.placed) {q : Rules.Question}
    (hq : q ∈ question t env) : (∀ d ∈ Rules.derivations (v.table s) S.placed q p, Clean S p d.key.support) ∧
      (∀ d ∈ Rules.stopsAt (v.table s) S.placed q p, Clean S p d.support) ∧
      ∀ d ∈ Rules.unlinkedAt (v.table s) S.placed q p, Clean S p d.support := by
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨ha, -, hc⟩ := Rules.mem_derivations.1 hd
    exact clean_chain hp (h.view.subjects t env q hq p ha).1 hc
  · unfold Rules.stopsAt at hd
    split at hd
    · next ha =>
      obtain ⟨r, -, hd⟩ := List.mem_flatMap.1 hd
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hd
      exact clean_stuck hp (h.view.subjects t env q hq p ha).1 hy
    · cases hd
  · unfold Rules.unlinkedAt at hd
    split at hd
    · next ha =>
      obtain ⟨r, -, hd⟩ := List.mem_flatMap.1 hd
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hd
      exact clean_chain hp (h.view.subjects t env q hq p ha).1 (List.mem_filter.1 hy).1
    · cases hd

theorem Says.gives (h : Seen v s S G) (hp : p ∈ s.placed) (hx : Says v s S G t env p x)
    {d : Derivation} : d ∈ x.derivations ↔ p ∈ S.placed ∧ Gives (v.table s) S t env p d := by
  rw [hx.derivations, h.mem_at hp]; rfl

theorem known_ok {s : Snapshot} (hs : s.Ok) : Query.KnownOk (known s) := by
  have hi : ∀ q : Placed → Bool, (ids (s.placed.filter q)).Pairwise (· < ·) := fun q => by
    refine List.Pairwise.sublist (List.filter_sublist.map _) ?_
    rw [Snapshot.placed_ids hs]; exact List.pairwise_lt_range
  refine ⟨?_, fun k hk => ?_⟩
  · simp only [Mitos.Respond.known, List.map_map, Function.comp_def, List.map_id']
    exact sorted_increasing _
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
    refine ⟨fun hn => ?_, hi _⟩
    obtain ⟨y, hy, he⟩ := List.mem_filterMap.1 (mem_sorted.1 he)
    have := List.map_eq_nil_iff.1 hn
    exact List.filter_eq_nil_iff.1 this y hy (by simp [he])

/-- Two keys of one question are of one derivation. -/
theorem Says.key_inj (h : Seen v s S G) (hp : p ∈ s.placed) (hx : Says v s S G t env p x)
    {d d' : Derivation} (hd : d ∈ x.derivations) (hd' : d' ∈ x.derivations) (hk : d.key = d'.key) :
    d = d' := by
  obtain ⟨hm, q, hq, hd⟩ := (hx.gives h hp).1 hd
  obtain ⟨-, q', hq', hd'⟩ := (hx.gives h hp).1 hd'
  cases Option.mem_unique hq hq'
  exact (Rules.key_inj h.view.table h.scan hm hm hd hd' hk).2

instance : Std.TransCmp fun a b : Derivation => Query.Key.order a.key b.key where
  eq_swap := Std.OrientedCmp.eq_swap (cmp := Query.Key.order)
  isLE_trans := Std.TransCmp.isLE_trans (cmp := Query.Key.order)

/-- The derivations in order. -/
theorem Says.mem_sorted (h : Seen v s S G) (hp : p ∈ s.placed) (hx : Says v s S G t env p x)
    {d : Derivation} : d ∈ sortBy (Query.Key.order ·.key ·.key) x.derivations ↔
      d ∈ x.derivations :=
  mem_sortBy fun _ ha _ hb he => hx.key_inj h hp ha hb (key_order_eq he)

/-! ## The answers -/

/-- The derivations by value, in order. -/
abbrev groups (x : Said) : List (Value × List Derivation) :=
  group (sortBy (Query.Key.order ·.key ·.key) x.derivations)

theorem groups_spec (x : Said) : Grouped (fun a b => Query.Key.Before a.key b.key)
    (sortBy (Query.Key.order ·.key ·.key) x.derivations) (groups x) :=
  group_spec (sortBy_increasing _)

/-- The members of the groups are the derivations. -/
theorem Says.mem_groups (h : Seen v s S G) (hp : p ∈ s.placed) (hx : Says v s S G t env p x)
    {d : Derivation} : (∃ g ∈ groups x, d ∈ g.2) ↔ d ∈ x.derivations := by
  have hs := groups_spec x
  rw [← hx.mem_sorted h hp]
  constructor
  · rintro ⟨g, hg, hd⟩
    rw [(hs.whole g hg).1] at hd
    exact (List.mem_filter.1 hd).1
  · intro hd
    obtain ⟨g, hg, he⟩ := hs.every d hd
    exact ⟨g, hg, by rw [(hs.whole g hg).1]; simp [hd, he]⟩

theorem groups_value {x : Said} {g : Value × List Derivation} (hg : g ∈ groups x) {d : Derivation}
    (hd : d ∈ g.2) : d.value = g.1 := by
  rw [((groups_spec x).whole g hg).1] at hd
  simpa using (List.mem_filter.1 hd).2

theorem groups_nil (h : Seen v s S G) (hp : p ∈ s.placed) (hx : Says v s S G t env p x) :
    groups x = [] ↔ x.derivations = [] := by
  simp only [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro hn d hd
    obtain ⟨g, hg, -⟩ := (hx.mem_groups h hp).2 hd
    exact hn g hg
  · intro hn g hg
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ ((groups_spec x).whole g hg).2
    exact hn d ((hx.mem_groups h hp).1 ⟨g, hg, hd⟩)

/-! ## The finding -/

abbrev made (s : Snapshot) (fs : List Finding) (t : Topic) (env : Option String) (p : Placed)
    (x : Said) : Finding :=
  finish fs (draft (Mitos.Respond.known s) env p.id t x)

/-- The topics stand in the order of a trace. -/
def Ordered (fs : List Finding) : Prop := fs.Pairwise fun f g => f.topic.index < g.topic.index

theorem mem_blockers {fs : List Finding} {f : Finding} {r : Reason} : r ∈ f.blockers fs ↔
    ∃ g ∈ fs, g.topic ∈ f.topic.restsOn ∧ g.settled = false ∧ r = .restsOn g.topic g.outcome := by
  simp only [Finding.blockers, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', and_assoc]
  exact exists_congr fun g => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => eq_comm

theorem blockers_increasing {fs : List Finding} (ho : Ordered fs) (f : Finding) :
    Increasing Reason.order (f.blockers fs) := by
  refine List.pairwise_map.2 ((List.Pairwise.sublist List.filter_sublist ho).imp fun {a b} hab => ?_)
  simpa [Reason.order, List.compare_eq_compareLex, List.compareLex_cons_cons,
    Nat.compare_eq_lt, compareOfLessAndEq] using hab

theorem Says.reasons_eq (hx : Says v s S G t env p x) :
    reasons (Mitos.Respond.known s) t env x =
      reasonsAt (v.table s) (Mitos.Respond.known s) S t env p.id := by
  simp only [reasons, reasonsAt, hx.derivations, hx.stops, hx.unlinked]

theorem reasons_plain {ks : List EnvName} {t : Topic} {env : Option String} {x : Said} {r : Reason}
    (hr : r ∈ reasons ks t env x) : r.isRestsOn = false := by
  unfold reasons at hr
  split at hr
  · cases List.mem_singleton.1 hr; rfl
  · simp only [List.mem_append, List.mem_map] at hr
    rcases hr with ((hr | hr) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩
    · split at hr
      · cases List.mem_singleton.1 hr; rfl
      · cases hr
    · split at hr
      · cases List.mem_singleton.1 hr; rfl
      · cases hr
    · rfl
    · rfl

/-- Sorting loses no reason. -/
theorem mem_reasons {fs : List Finding} (ho : Ordered fs) {i : Nat} {r : Reason} :
    r ∈ (finish fs (draft ks env i t x)).reasons ↔
      r ∈ reasons ks t env x ∨ r ∈ (draft ks env i t x).blockers fs := by
  refine (mem_sortBy ?_).trans List.mem_append
  intro a ha b hb he
  have hr := reason_order_eq he
  rcases List.mem_append.1 ha with ha | ha <;> rcases List.mem_append.1 hb with hb | hb
  · have ks_of : ∀ r ∈ reasons ks t env x, ∀ l, (r = .noEnvironment l ∨ r = .unknownEnvironment l) →
        l = ks := by
      intro r hr l hl
      unfold reasons at hr
      split at hr
      · cases List.mem_singleton.1 hr; simpa [eq_comm] using hl
      · simp only [List.mem_append, List.mem_map] at hr
        rcases hr with ((hr | hr) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩
        · split at hr
          · cases List.mem_singleton.1 hr; simp at hl
          · cases hr
        · split at hr
          · cases List.mem_singleton.1 hr; simpa [eq_comm] using hl
          · cases hr
        · simp at hl
        · simp at hl
    have ha' := reasons_plain ha
    have hb' := reasons_plain hb
    have ka := ks_of a ha
    have kb := ks_of b hb
    cases a <;> cases b <;> simp_all [reasonRank, Query.Reason.isRestsOn]
  · obtain ⟨g, -, -, -, rfl⟩ := mem_blockers.1 hb
    have := reasons_plain ha
    cases a <;> simp_all [reasonRank, Query.Reason.isRestsOn]
  · obtain ⟨g, -, -, -, rfl⟩ := mem_blockers.1 ha
    have := reasons_plain hb
    cases b <;> simp_all [reasonRank, Query.Reason.isRestsOn]
  · refine List.inj_on_of_nodup_map (f := reasonRank) (List.nodup_iff_pairwise_ne.2
      (List.pairwise_map.2 ((blockers_increasing ho _).imp fun {a b} h e => ?_))) ha hb hr
    have : Reason.order a b = .eq := by
      rw [reason_order]; simp only [compareLex, compareOn, e, Std.ReflCmp.compare_self]; rfl
    rw [this] at h; cases h

theorem made_hasOpen {fs : List Finding} (ho : Ordered fs) {i : Nat} :
    (finish fs (draft ks env i t x)).hasOpen = (draft ks env i t x).hasOpen := by
  rw [Bool.eq_iff_iff]
  simp only [Finding.hasOpen, List.any_eq_true, mem_reasons ho]
  constructor
  · rintro ⟨r, hr | hr, hu⟩
    · exact ⟨r, hr, hu⟩
    · obtain ⟨g, -, -, -, rfl⟩ := mem_blockers.1 hr; cases hu
  · rintro ⟨r, hr, hu⟩; exact ⟨r, .inl hr, hu⟩

/-- A finding is settled or not before its statuses are known. -/
theorem made_settled {fs : List Finding} (ho : Ordered fs) {i : Nat} :
    (finish fs (draft ks env i t x)).settled = (draft ks env i t x).settled := by
  have hw : ((finish fs (draft ks env i t x)).witnesses.any fun w => w.assumes.all (!·.isAI)) =
      (draft ks env i t x).witnesses.any fun w => w.assumes.all (!·.isAI) := by
    simp only [Finding.witnesses, finish, List.any_flatMap, List.any_map, Function.comp_def]
  simp only [Finding.settled, made_hasOpen ho, hw]
  rfl

/-- The witnesses of a finding, by their derivations. -/
theorem mem_made {fs : List Finding} {i : Nat} {a : Answer} :
    a ∈ (finish fs (draft ks env i t x)).answers ↔ ∃ g ∈ groups x, a = ⟨g.1, g.2.map fun d =>
      ⟨d.key, d.origins.eraseDups, if (draft ks env i t x).outcome == .one &&
        (draft ks env i t x).gaps.isEmpty && !(draft ks env i t x).hasOpen &&
        ((draft ks env i t x).blockers fs).isEmpty && d.origins.eraseDups.all (!·.isAI)
        then .confirmed else .inferred⟩⟩ := by
  have : (finish fs (draft ks env i t x)).answers = (groups x).map _ :=
    (List.map_map ..).trans (List.map_congr_left fun g _ => by
      simp only [Function.comp_apply, List.map_map]; rfl)
  rw [this, List.mem_map]
  exact exists_congr fun g => and_congr_right fun _ => eq_comm

theorem mem_made_witness {fs : List Finding} {i : Nat} {w : Witness}
    (hw : w ∈ (finish fs (draft ks env i t x)).witnesses) :
    ∃ g ∈ groups x, ∃ d ∈ g.2, w.key = d.key := by
  obtain ⟨a, ha, hw⟩ := List.mem_flatMap.1 hw
  obtain ⟨g, hg, rfl⟩ := mem_made.1 ha
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hw
  exact ⟨g, hg, d, hd, rfl⟩

theorem made_answers_nil {fs : List Finding} {i : Nat} :
    (finish fs (draft ks env i t x)).answers = [] ↔ groups x = [] := by
  simp only [finish, draft, List.map_eq_nil_iff]

/-- **A finding holds what the rules say.** -/
theorem made_exact (h : Seen v s S G) (hp : p ∈ s.placed) (hx : Says v s S G t env p x)
    {fs : List Finding} (ho : Ordered fs) : FindingExact v s G S env (made s fs t env p x) := by
  refine ⟨fun y => ?_, fun r => ?_, fun n => ?_⟩
  · obtain ⟨val, k⟩ := y
    rw [Mitos.Respond.mem_pairs, show (made s fs t env p x).topic = t from rfl,
      show (made s fs t env p x).subject = p.id from rfl, ← hx.derivations]
    simp only [List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨a, ha, rfl, w, hw, rfl⟩
      obtain ⟨g, hg, rfl⟩ := mem_made.1 ha
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hw
      exact ⟨d, (hx.mem_groups h hp).1 ⟨g, hg, hd⟩, groups_value hg hd, rfl⟩
    · rintro ⟨d, hd, rfl, rfl⟩
      obtain ⟨g, hg, hd⟩ := (hx.mem_groups h hp).2 hd
      exact ⟨_, mem_made.2 ⟨g, hg, rfl⟩, (groups_value hg hd).symm, _, List.mem_map_of_mem hd, rfl⟩
  · rw [List.mem_filter, mem_reasons ho, hx.reasons_eq]
    constructor
    · rintro ⟨hr | hr, hn⟩
      · exact hr
      · obtain ⟨g, -, -, -, rfl⟩ := mem_blockers.1 hr; cases hn
    · intro hr
      exact ⟨.inl hr, by rw [reasons_plain (hx.reasons_eq ▸ hr)]; rfl⟩
  · show n ∈ x.gaps ↔ _
    rw [hx.gaps]; rfl

theorem no_question {G : List Gap} (hG : ∀ g ∈ G, g ∈ Mitos.Respond.gapsOf s) :
    ∀ g ∈ G, g.isQuestion = false := by
  intro g hg
  have := hG g hg
  simp only [Mitos.Respond.gapsOf, List.mem_append, List.mem_map, List.mem_filterMap] at this
  rcases this with (⟨f, -, hf⟩ | ⟨x, -, rfl⟩) | hg
  · unfold Mitos.Respond.fileGap at hf
    split at hf <;> cases hf <;> rfl
  · rfl
  · split at hg
    · cases hg
    · cases List.mem_singleton.1 hg; rfl

/-- One occurrence is one value. -/
theorem Says.value_of_ref (h : Seen v s S G) (hp : p ∈ s.placed) (hx : Says v s S G t env p x)
    {d d' : Derivation} (hd : d ∈ x.derivations) (hd' : d' ∈ x.derivations) {i : Nat}
    (hi : i ∈ d.value.refs) (hi' : i ∈ d'.value.refs) : d.value = d'.value := by
  have g := ((hx.gives h hp).1 hd).2
  have g' := ((hx.gives h hp).1 hd').2
  have k := (h.view.values S h.scan t env p d g).1
  have k' := (h.view.values S h.scan t env p d' g').1
  cases e : d.value <;> cases e' : d'.value <;> simp_all [Value.refs] <;>
    cases t <;> simp_all [Query.Topic.takes]
  exact h.view.program S h.scan p d d' _ _ _ g g' e e'

theorem Says.env_known (h : Seen v s S G) (hp : p ∈ s.placed) (hx : Says v s S G t env p x)
    (ht : t.takesEnv = true) {d : Derivation} (hd : d ∈ x.derivations) :
    ∃ e, env = some e ∧ e ∈ d.key.param ∧ ∃ k ∈ Mitos.Respond.known s, k.name = e := by
  have g := ((hx.gives h hp).1 hd).2
  cases env with
  | none => obtain ⟨q, hq, -⟩ := g; cases t <;> simp [question, Query.Topic.takesEnv] at hq ht
  | some e =>
    obtain ⟨h1, y, hy, he⟩ := h.view.named S h.scan t e p d ht g
    refine ⟨e, rfl, h1, _, List.mem_map_of_mem (Mitos.Respond.mem_sorted.2 (List.mem_filterMap.2
      ⟨y, h.sub y hy, he⟩)), rfl⟩

/-- All that a finding follows from its subject is a supported observation that the rules saw. -/
theorem made_premises (h : Seen v s S G) (hp : p ∈ s.placed) (hx : Says v s S G t env p x)
    {fs : List Finding} (ho : Ordered fs) {i : Nat}
    (hi : i ∈ (made s fs t env p x).witnesses.flatMap (·.key.support) ++
      (made s fs t env p x).reasons.flatMap Reason.premises) :
    ∃ y ∈ S.placed, y.id = i ∧ y.gap = false := by
  simp only [List.mem_append, List.mem_flatMap] at hi
  rcases hi with ⟨w, hw, hi⟩ | ⟨r, hr, hi⟩
  · obtain ⟨g, hg, d, hd, hk⟩ := mem_made_witness hw
    obtain ⟨hm, q, hq, hd⟩ := (hx.gives h hp).1 ((hx.mem_groups h hp).1 ⟨g, hg, hd⟩)
    exact ((h.clean hm hq).1 d hd).2 i (hk ▸ hi)
  · rcases (mem_reasons ho).1 hr with hr | hr
    · rw [hx.reasons_eq] at hr
      unfold reasonsAt at hr
      split at hr
      · cases List.mem_singleton.1 hr; cases hi
      · simp only [List.mem_append, List.mem_map] at hr
        rcases hr with ((hr | hr) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩
        · split at hr
          · cases List.mem_singleton.1 hr; cases hi
          · cases hr
        · split at hr
          · cases List.mem_singleton.1 hr; cases hi
          · cases hr
        · obtain ⟨hm, q, hq, hd⟩ := (h.mem_at hp).1 hd
          exact ((h.clean hm hq).2.1 d hd).2 i hi
        · obtain ⟨hm, q, hq, hd⟩ := (h.mem_at hp).1 hd
          exact ((h.clean hm hq).2.2 d hd).2 i hi
    · obtain ⟨g, -, -, -, rfl⟩ := mem_blockers.1 hr; cases hi

/-! ### A well-formed finding -/

/-- `ev` holds what the snapshot does for all that the finding names. -/
theorem made_ok (h : Seen v s S G) (hp : p ∈ s.placed) (hx : Says v s S G t env p x)
    {fs : List Finding} (ho : Ordered fs) {ev : List Placed}
    (ha : Agree s ev (made s fs t env p x).refs) :
    (made s fs t env p x).Ok ev G ((made s fs t env p x).blockers fs).isEmpty := by
  have hs := groups_spec x
  have gd : ∀ g ∈ groups x, ∀ d ∈ g.2, d ∈ x.derivations := fun g hg d hd =>
    (hx.mem_groups h hp).1 ⟨g, hg, hd⟩
  have vals : (made s fs t env p x).answers.map (·.value) = (groups x).map (·.1) := by
    simp only [made, finish, draft, List.map_map, Function.comp_def]
  have sorted : ∀ g ∈ groups x, (g.2.map (·.key)).Pairwise Query.Key.Before := fun g hg => by
    rw [(hs.whole g hg).1]
    exact List.pairwise_map.2 (.sublist List.filter_sublist
      (sortBy_increasing (o := fun a b : Derivation => Query.Key.order a.key b.key) x.derivations))
  have differ : ∀ g ∈ groups x, ∀ g' ∈ groups x, g.1 = g'.1 → g = g' := fun g hg g' hg' he =>
    List.inj_on_of_nodup_map hs.nodup hg hg' he
  have nd : (groups x).Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.1 (List.Nodup.of_map _ hs.nodup)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, sortBy_increasing _, ?_, ?_, ?_, ?_⟩
  · show t.outcome _ = t.outcome _
    simp only [finish, draft, List.length_map]
  · rw [vals]; exact hs.nodup
  · have : ((made s fs t env p x).answers.flatMap (·.value.refs)) = (groups x).flatMap (·.1.refs) := by
      simp only [made, finish, draft, List.map_map, List.flatMap_map, Function.comp_def]
    rw [this]
    refine List.nodup_flatMap.2 ⟨fun g _ => by cases g.1 <;> simp [Value.refs], ?_⟩
    refine nd.imp_of_mem fun {g g'} hg hg' hne i hi hi' => hne (differ g hg g' hg' ?_)
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ (hs.whole g hg).2
    obtain ⟨d', hd'⟩ := List.exists_mem_of_ne_nil _ (hs.whole g' hg').2
    dsimp only at hi hi'
    rw [← groups_value hg hd] at hi ⊢
    rw [← groups_value hg' hd'] at hi' ⊢
    exact hx.value_of_ref h hp (gd g hg d hd) (gd g' hg' d' hd') hi hi'
  · intro a hma
    obtain ⟨g, hg, rfl⟩ := mem_made.1 hma
    have all : ∀ d ∈ g.2, t.takes g.1 = true ∧ Query.InEnv env g.1 ∧
        Query.Value.In (ids d.chain) g.1 := fun d hd => by
      rw [← groups_value hg hd]
      exact h.view.values S h.scan t env p d ((hx.gives h hp).1 (gd g hg d hd)).2
    obtain ⟨d0, hd0⟩ := List.exists_mem_of_ne_nil _ (hs.whole g hg).2
    obtain ⟨tk, ie, -⟩ := all d0 hd0
    refine ⟨by simpa using (hs.whole g hg).2, tk, ?_, ?_, ?_⟩
    · show Query.InEnv (if t.takesEnv then env else none) g.1
      cases hv : g.1 <;> simp only [hv, Query.InEnv] at ie ⊢
      rw [hv] at tk
      cases t <;> simp [Query.Topic.takes] at tk
      simpa [Query.Topic.takesEnv] using ie
    · simpa [List.map_map, Function.comp_def] using sorted g hg
    · intro w hw
      have hwr := Mitos.Respond.support_refs hma hw
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hw
      have hdx := gd g hg d hd
      obtain ⟨hm, q, hq, hdq⟩ := (hx.gives h hp).1 hdx
      refine ⟨((h.clean hm hq).1 d hdq).1, (all d hd).2.2, fun e he => ?_, ?_, ?_⟩
      · have he : e ∈ if t.takesEnv then env else none := Option.mem_toList.1 he
        split at he
        · next ht =>
          obtain ⟨e', rfl, h1, -⟩ := hx.env_known h hp ht hdx
          cases he; exact h1
        · cases he
      · rw [origins, Mitos.Respond.filterMap_look (ha.mono hwr)]
        refine (congrArg List.eraseDups (Mitos.Respond.origins_of
          (Mitos.Respond.placed_nodup h.snapshot) fun y hy => ?_)).symm
        exact h.sub y (Rules.chain_mem hm hdq y hy)
      · show (if _ then Mitos.Status.confirmed else .inferred) = _ ↔ _
        rw [show (made s fs t env p x).hasOpen = _ from made_hasOpen ho,
          show (made s fs t env p x).blockers fs =
            (draft (Mitos.Respond.known s) env p.id t x).blockers fs from rfl,
          show (made s fs t env p x).outcome =
            (draft (Mitos.Respond.known s) env p.id t x).outcome from rfl,
          show (made s fs t env p x).gaps =
            (draft (Mitos.Respond.known s) env p.id t x).gaps from rfl]
        split
        · next hc =>
          simpa [and_assoc, and_left_comm] using hc
        · next hc =>
          simp only [reduceCtorEq, false_iff]
          simpa [and_assoc, and_left_comm] using hc
  · have : (made s fs t env p x).answers.filterMap (fun a => a.witnesses.head?.map (·.key)) =
        (groups x).filterMap fun g => g.2.head?.map (·.key) := by
      simp only [made, finish, draft, List.filterMap_map, Function.comp_def, witness,
        List.head?_map, Option.map_map]
    rw [this]
    refine List.pairwise_filterMap.2 (hs.heads.imp fun {g g'} hb k hk k' hk' => ?_)
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hk
    obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.1 hk'
    exact hb d hd d' hd'
  · have : (made s fs t env p x).witnesses.map (·.key) =
        (groups x).flatMap fun g => g.2.map (·.key) := by
      simp only [Finding.witnesses, made, finish, draft, List.map_map, List.map_flatMap,
        List.flatMap_map, Function.comp_def, witness]
    rw [this]
    refine List.nodup_flatMap.2 ⟨fun g hg => (sorted g hg).imp fun {a b} hb he => ?_, ?_⟩
    · subst he; exact Mitos.Respond.key_asymm _ _ hb hb
    · refine nd.imp_of_mem fun {g g'} hg hg' hne k hk hk' => hne (differ g hg g' hg' ?_)
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hk
      obtain ⟨d', hd', he⟩ := List.mem_map.1 hk'
      rw [← groups_value hg hd, ← groups_value hg' hd',
        hx.key_inj h hp (gd g hg d hd) (gd g' hg' d' hd') he.symm]
  · intro hn hr
    have hd := (groups_nil h hp hx).1 (made_answers_nil.1 hn)
    have none : ∀ r, r ∉ reasons (Mitos.Respond.known s) t env x := fun r m => by
      have := (mem_reasons (i := p.id) ho).2 (.inl m)
      rw [show (finish fs _).reasons = _ from hr] at this
      cases this
    unfold reasons at none
    split at none
    · exact none _ List.mem_cons_self
    · cases hc : x.stops with
      | nil => exact none .noRule (by simp [hd, hc])
      | cons y l => exact none (.stopped y.rule y.param y.support (Mitos.Respond.sorted y.wants)) (by simp [hc])
  · have stop : ∀ r ∈ (made s fs t env p x).reasons, r.isStopped = true → x.stops ≠ [] := by
      intro r hr hs hn
      rcases (mem_reasons ho).1 hr with hr | hr
      · unfold reasons at hr
        split at hr
        · cases List.mem_singleton.1 hr; cases hs
        · simp only [hn, List.map_nil, List.append_nil, List.mem_append, List.mem_map] at hr
          rcases hr with (hr | hr) | ⟨_, -, rfl⟩
          · split at hr
            · cases List.mem_singleton.1 hr; cases hs
            · cases hr
          · split at hr
            · cases List.mem_singleton.1 hr; cases hs
            · cases hr
          · cases hs
      · obtain ⟨g, -, -, -, rfl⟩ := mem_blockers.1 hr; cases hs
    intro r hr
    rcases (mem_reasons ho).1 hr with hr | hr
    · unfold reasons at hr
      split at hr
      · next hc =>
        cases List.mem_singleton.1 hr
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
        exact ⟨hc.1, by simp [made, finish, draft, hc.2], known_ok h.snapshot⟩
      · next hc =>
        simp only [List.mem_append, List.mem_map] at hr
        rcases hr with ((hr | hr) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩
        · split at hr
          · next hn =>
            cases List.mem_singleton.1 hr
            simp only [Bool.and_eq_true, List.isEmpty_iff] at hn
            refine ⟨made_answers_nil.2 ((groups_nil h hp hx).2 hn.1), fun r hr => ?_⟩
            exact Bool.eq_false_iff.2 fun hs => stop r hr hs hn.2
          · cases hr
        · split at hr
          · next hn =>
            cases List.mem_singleton.1 hr
            simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hn
            have hf : (made s fs t env p x).env = env := by simp [made, finish, draft, hn.1]
            refine ⟨hn.1, made_answers_nil.2 ((groups_nil h hp hx).2 ?_), ?_, ?_, known_ok h.snapshot⟩
            · refine List.eq_nil_iff_forall_not_mem.2 fun d hd => ?_
              obtain ⟨e, rfl, -, k, hk, rfl⟩ := hx.env_known h hp hn.1 hd
              exact hn.2 k hk rfl
            · rw [hf]; rintro rfl; simp [hn.1] at hc
            · intro k hk he; exact hn.2 k hk (by rw [← he, hf])
          · cases hr
        · rw [hx.stops] at hd
          obtain ⟨hm, q, hq, hd⟩ := (h.mem_at hp).1 hd
          exact ⟨((h.clean hm hq).2.1 d hd).1, sorted_increasing _⟩
        · rw [hx.unlinked] at hd
          obtain ⟨hm, q, hq, hd⟩ := (h.mem_at hp).1 hd
          exact ⟨((h.clean hm hq).2.2 d hd).1, sorted_increasing _⟩
    · obtain ⟨g, -, ht, -, rfl⟩ := mem_blockers.1 hr; exact ht
  · show x.gaps.Pairwise _
    rw [hx.gaps]
    refine List.Pairwise.sublist (List.filter_sublist.map _) ?_
    rw [List.zipIdx_map_snd]
    exact List.pairwise_lt_range'
  · intro n hn
    replace hn : n ∈ x.gaps := hn
    rw [hx.gaps] at hn
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
    have := List.snd_lt_of_mem_zipIdx (List.mem_filter.1 hg).1
    simpa using this
  · intro g hg hq
    rw [no_question h.gaps g.1 (List.fst_mem_of_mem_zipIdx hg)] at hq
    cases hq

/-- Everything that a finding names is in the snapshot. -/
theorem made_refs (h : Seen v s S G) (hp : p ∈ s.placed) (hx : Says v s S G t env p x)
    {fs : List Finding} (ho : Ordered fs) {i : Nat}
    (hi : i ∈ (made s fs t env p x).refs) : i ∈ ids s.placed := by
  have pr {i} (hi : i ∈ (made s fs t env p x).witnesses.flatMap (·.key.support) ++
      (made s fs t env p x).reasons.flatMap Reason.premises) : i ∈ ids s.placed := by
    obtain ⟨y, hy, rfl, -⟩ := made_premises h hp hx ho hi
    exact List.mem_map_of_mem (h.sub y hy)
  simp only [Finding.refs, List.mem_cons, List.mem_append, List.mem_flatMap] at hi
  rcases hi with (rfl | ⟨a, ha, hi | ⟨w, hw, hi⟩⟩) | ⟨r, hr, hi⟩
  · exact List.mem_map_of_mem hp
  · obtain ⟨g, hg', rfl⟩ := mem_made.1 ha
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ ((groups_spec x).whole g hg').2
    have hdx := (hx.mem_groups h hp).1 ⟨g, hg', hd⟩
    have hv := (h.view.values S h.scan t env p d ((hx.gives h hp).1 hdx).2).2.2
    rw [groups_value hg' hd] at hv
    have hc : i ∈ ids d.chain := by
      cases e : g.1 <;> simp only [e, Value.refs, List.mem_singleton, List.not_mem_nil] at hi
      · subst hi; rw [e] at hv
        exact List.mem_of_mem_tail (List.mem_of_getLast? hv)
      · subst hi; rw [e] at hv
        exact List.mem_of_mem_tail hv
    refine pr (List.mem_append_left _ (List.mem_flatMap.2
      ⟨_, List.mem_flatMap.2 ⟨_, ha, List.mem_map_of_mem hd⟩, hc⟩))
  · exact pr (List.mem_append_left _ (List.mem_flatMap.2
      ⟨w, List.mem_flatMap.2 ⟨a, ha, hw⟩, hi⟩))
  · by_cases hm : i ∈ r.premises
    · exact pr (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hm⟩))
    · have hk : i ∈ (Mitos.Respond.known s).flatMap (·.support) := by
        rcases (mem_reasons ho).1 hr with hr | hr
        · unfold reasons at hr
          split at hr
          · cases List.mem_singleton.1 hr; exact hi
          · simp only [List.mem_append, List.mem_map] at hr
            rcases hr with ((hr | hr) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩
            · split at hr
              · cases List.mem_singleton.1 hr; cases hi
              · cases hr
            · split at hr
              · cases List.mem_singleton.1 hr; exact hi
              · cases hr
            · exact absurd hi hm
            · exact absurd hi hm
        · obtain ⟨g, -, -, -, rfl⟩ := mem_blockers.1 hr; cases hi
      obtain ⟨k, hk, hi⟩ := List.mem_flatMap.1 hk
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hk
      exact (List.filter_sublist.map _).subset hi

end

end Mitos.Proofs.Respond
