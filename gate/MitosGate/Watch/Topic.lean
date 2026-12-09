module

public import MitosGate.Land

@[expose] public section

namespace MitosGate.Watch

open Land (Pr)

inductive Scope
  | repo
  | items (ns : List Pr)
  deriving DecidableEq, Repr

def Scope.covers : Scope → Pr → Bool
  | .repo, _ => true
  | .items ns, p => ns.contains p

def Scope.meets : Scope → Scope → Bool
  | .repo, _ => true
  | _, .repo => true
  | .items ns, .items ms => ns.any ms.contains

inductive Kind
  | words
  | agents
  | peers
  | passed
  | failed
  | pulls
  | outside
  | alarms
  deriving DecidableEq, Repr

def Kind.every : List Kind :=
  [.words, .agents, .peers, .passed, .failed, .pulls, .outside, .alarms]

def Kind.name : Kind → String
  | .words => "words"
  | .agents => "agents"
  | .peers => "peers"
  | .passed => "passed"
  | .failed => "failed"
  | .pulls => "pulls"
  | .outside => "outside"
  | .alarms => "alarms"

def Kind.ofName? (s : String) : Option Kind := Kind.every.find? (·.name == s)

structure Kinds where
  words : Bool := false
  agents : Bool := false
  peers : Bool := false
  passed : Bool := false
  failed : Bool := false
  pulls : Bool := false
  outside : Bool := false
  alarms : Bool := false
  deriving DecidableEq, Repr

def Kinds.has (ks : Kinds) : Kind → Bool
  | .words => ks.words
  | .agents => ks.agents
  | .peers => ks.peers
  | .passed => ks.passed
  | .failed => ks.failed
  | .pulls => ks.pulls
  | .outside => ks.outside
  | .alarms => ks.alarms

def Kinds.add (ks : Kinds) : Kind → Kinds
  | .words => { ks with words := true }
  | .agents => { ks with agents := true }
  | .peers => { ks with peers := true }
  | .passed => { ks with passed := true }
  | .failed => { ks with failed := true }
  | .pulls => { ks with pulls := true }
  | .outside => { ks with outside := true }
  | .alarms => { ks with alarms := true }

def Kinds.ofList (ks : List Kind) : Kinds := ks.foldl Kinds.add {}

def Kinds.items (ks : Kinds) : List Kind := Kind.every.filter ks.has

def Kinds.everyButPeers : Kinds :=
  { words := true, agents := true, passed := true, failed := true, pulls := true, outside := true,
    alarms := true }

structure Rides where
  passed : Bool := false
  failed : Bool := false
  outside : Bool := false
  alarms : Bool := false
  deriving DecidableEq, Repr

def Rides.has (r : Rides) : Kind → Bool
  | .passed => r.passed
  | .failed => r.failed
  | .outside => r.outside
  | .alarms => r.alarms
  | .words | .agents | .peers | .pulls => false

def Rides.add? (r : Rides) : Kind → Option Rides
  | .passed => some { r with passed := true }
  | .failed => some { r with failed := true }
  | .outside => some { r with outside := true }
  | .alarms => some { r with alarms := true }
  | .words | .agents | .peers | .pulls => none

def Rides.ofKinds? (ks : List Kind) : Option Rides := ks.foldlM Rides.add? {}

def Rides.items (r : Rides) : List Kind := Kind.every.filter r.has

def Rides.byDefault : Rides := { outside := true }

structure Topic where
  hears : Kinds := Kinds.everyButPeers
  on : Scope := .repo
  deriving DecidableEq, Repr

def Topic.catchAll (t : Topic) : Bool :=
  t.on == .repo && Kind.every.all fun k => k == .peers || t.hears.has k

structure Subscription where
  topic : Topic := {}
  rides : Rides := Rides.byDefault
  deriving DecidableEq, Repr

inductive Flag
  | topics (ks : List Kind)
  | on (ns : List Pr)
  | ride (ks : List Kind)
  deriving DecidableEq, Repr

def Subscription.flags (sub : Subscription) : List Flag :=
  (if sub.topic.hears = Kinds.everyButPeers then [] else [.topics sub.topic.hears.items]) ++
  (match sub.topic.on with
    | .repo => []
    | .items ns => [.on ns]) ++
  (if sub.rides = Rides.byDefault then [] else [.ride sub.rides.items])

def Subscription.add? (sub : Subscription) : Flag → Option Subscription
  | .topics ks =>
    if ks.isEmpty then none
    else some { sub with topic := { sub.topic with hears := Kinds.ofList ks } }
  | .on ns =>
    if ns.isEmpty || !decide (ns.Pairwise (· < ·)) then none
    else some { sub with topic := { sub.topic with on := .items ns } }
  | .ride ks => (Rides.ofKinds? ks).map fun r => { sub with rides := r }

def Subscription.ofFlags? (fs : List Flag) : Option Subscription :=
  fs.foldlM Subscription.add? {}

def Subscription.canonical (sub : Subscription) : Bool :=
  sub.topic.hears != ({} : Kinds) && match sub.topic.on with
    | .repo => true
    | .items ns => !ns.isEmpty && decide (ns.Pairwise (· < ·))

def Topic.overlap (app app' : String) (t t' : Topic) : List Kind :=
  if t.on.meets t'.on && !t.catchAll && !t'.catchAll then
    Kind.every.filter fun k => t.hears.has k && t'.hears.has k &&
      (app == app' || !(k == .agents || k == .peers))
  else []

theorem Kind.mem_every (k : Kind) : k ∈ Kind.every := by
  cases k <;> simp [Kind.every]

theorem Kinds.mem_items {ks : Kinds} {k : Kind} : k ∈ ks.items ↔ ks.has k = true := by
  simp [Kinds.items, List.mem_filter, Kind.mem_every]

theorem Rides.mem_items {r : Rides} {k : Kind} : k ∈ r.items ↔ r.has k = true := by
  simp [Rides.items, List.mem_filter, Kind.mem_every]

theorem Kinds.ofList_items (ks : Kinds) : Kinds.ofList ks.items = ks := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := ks
  revert a b c d e f g h
  decide +kernel

theorem Kinds.items_ne_nil {ks : Kinds} (h : ks ≠ {}) : ks.items ≠ [] := by
  obtain ⟨a, b, c, d, e, f, g, h'⟩ := ks
  revert a b c d e f g h'
  decide +kernel

theorem Rides.ofKinds?_items (r : Rides) : Rides.ofKinds? r.items = some r := by
  obtain ⟨a, b, c, d⟩ := r
  revert a b c d
  decide +kernel

theorem Topic.catchAll_iff (t : Topic) :
    t.catchAll = true ↔ t.on = .repo ∧ ∀ k : Kind, k ≠ .peers → t.hears.has k = true := by
  simp only [Topic.catchAll, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true]
  refine and_congr_right fun _ => ⟨fun h k hk => (h k (Kind.mem_every k)).resolve_left hk,
    fun h k _ => ?_⟩
  by_cases hk : k = .peers
  · exact .inl hk
  · exact .inr (h k hk)

theorem Scope.covers_iff (sc : Scope) (p : Pr) :
    sc.covers p = true ↔ sc = .repo ∨ ∃ ns, sc = .items ns ∧ p ∈ ns := by
  cases sc <;> simp [Scope.covers]

theorem Scope.meets_iff (s s' : Scope) : s.meets s' = true ↔
    s = .repo ∨ s' = .repo ∨ ∃ ns ms p, s = .items ns ∧ s' = .items ms ∧ p ∈ ns ∧ p ∈ ms := by
  cases s <;> cases s' <;> simp [Scope.meets, List.any_eq_true]

theorem Kind.names :
    Kind.every.map (fun k => (k, k.name)) = [(.words, "words"), (.agents, "agents"),
      (.peers, "peers"), (.passed, "passed"), (.failed, "failed"), (.pulls, "pulls"),
      (.outside, "outside"), (.alarms, "alarms")] := rfl

theorem Kind.ofName?_eq_some_iff {s : String} {k : Kind} :
    Kind.ofName? s = some k ↔ s = k.name := by
  refine ⟨fun h => ?_, ?_⟩
  · have h' := List.find?_some (p := fun x : Kind => x.name == s) (l := Kind.every) h
    exact (beq_iff_eq.mp h').symm
  · rintro rfl
    cases k <;> decide +kernel

theorem Kinds.has_eq (ks : Kinds) : Kind.every.map ks.has =
    [ks.words, ks.agents, ks.peers, ks.passed, ks.failed, ks.pulls, ks.outside, ks.alarms] := rfl

theorem Kinds.has_add (ks : Kinds) (k j : Kind) : (ks.add k).has j = (j == k || ks.has j) := by
  cases k <;> cases j <;> rfl

theorem Kinds.has_ofList (ks : List Kind) (k : Kind) : (Kinds.ofList ks).has k = true ↔ k ∈ ks := by
  suffices ∀ acc, (ks.foldl Kinds.add acc).has k = true ↔ acc.has k = true ∨ k ∈ ks by
    have h0 : ({} : Kinds).has k = false := by cases k <;> rfl
    rw [Kinds.ofList, this, h0]
    simp
  induction ks with
  | nil => simp
  | cons j ks ih =>
    intro acc
    rw [List.foldl_cons, ih, Kinds.has_add]
    simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons, or_assoc]
    exact or_left_comm

theorem Kinds.items_sublist (ks : Kinds) : ks.items.Sublist Kind.every := List.filter_sublist

theorem Kinds.has_everyButPeers (k : Kind) : Kinds.everyButPeers.has k = (k != .peers) := by
  cases k <;> rfl

theorem Rides.has_eq (r : Rides) :
    Kind.every.map r.has = [false, false, false, r.passed, r.failed, false, r.outside, r.alarms] :=
  rfl

theorem Rides.add?_eq_none_iff (r : Rides) (k : Kind) :
    r.add? k = none ↔ k = .words ∨ k = .agents ∨ k = .peers ∨ k = .pulls := by
  cases k <;> simp [Rides.add?]

theorem Rides.has_add? {r r' : Rides} {k : Kind} (h : r.add? k = some r') (j : Kind) :
    r'.has j = (j == k || r.has j) := by
  cases k <;> simp only [Rides.add?, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    cases j <;> rfl

theorem Rides.ofKinds?_eq_none_iff (ks : List Kind) : Rides.ofKinds? ks = none ↔
    ∃ k ∈ ks, k = .words ∨ k = .agents ∨ k = .peers ∨ k = .pulls := by
  suffices ∀ acc, ks.foldlM Rides.add? acc = none ↔
      ∃ k ∈ ks, k = .words ∨ k = .agents ∨ k = .peers ∨ k = .pulls from this {}
  induction ks with
  | nil => simp [List.foldlM]
  | cons j ks ih =>
    intro acc
    rw [List.foldlM_cons]
    cases h : acc.add? j with
    | none => exact iff_of_true rfl ⟨j, by simp, (Rides.add?_eq_none_iff acc j).mp h⟩
    | some s =>
      have hj : ¬(j = .words ∨ j = .agents ∨ j = .peers ∨ j = .pulls) := fun hb => by
        simp [(Rides.add?_eq_none_iff acc j).mpr hb] at h
      simp only [Option.bind_eq_bind, Option.bind_some, ih, List.mem_cons]
      constructor
      · rintro ⟨k, hk, h'⟩
        exact ⟨k, .inr hk, h'⟩
      · rintro ⟨k, rfl | hk, h'⟩
        · exact absurd h' hj
        · exact ⟨k, hk, h'⟩

theorem Rides.has_ofKinds? {ks : List Kind} {r : Rides} (h : Rides.ofKinds? ks = some r)
    (k : Kind) : r.has k = true ↔ k ∈ ks := by
  suffices ∀ acc, ks.foldlM Rides.add? acc = some r →
      (r.has k = true ↔ acc.has k = true ∨ k ∈ ks) by
    have h0 : ({} : Rides).has k = false := by cases k <;> rfl
    rw [this {} h, h0]
    simp
  clear h
  induction ks with
  | nil => simp [List.foldlM]
  | cons j ks ih =>
    intro acc h'
    rw [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h'
    obtain ⟨s, hs, h'⟩ := h'
    rw [ih s h', Rides.has_add? hs]
    simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons, or_assoc]
    exact or_left_comm

theorem Rides.items_sublist (r : Rides) : r.items.Sublist Kind.every := List.filter_sublist

theorem Rides.has_byDefault (k : Kind) : Rides.byDefault.has k = (k == .outside) := by
  cases k <;> rfl

theorem Subscription.flags_eq (hears : Kinds) (on : Scope) (rides : Rides) :
    Subscription.flags ⟨⟨hears, on⟩, rides⟩ =
      (if hears = Kinds.everyButPeers then [] else [.topics hears.items]) ++
        (match on with | .repo => [] | .items ns => [.on ns]) ++
        (if rides = Rides.byDefault then [] else [.ride rides.items]) := rfl

theorem Subscription.add?_eq (sub : Subscription) (ks : List Kind) (ns : List Pr) :
    sub.add? (.topics ks) =
        (if ks = [] then none else some ⟨{ sub.topic with hears := Kinds.ofList ks }, sub.rides⟩) ∧
      sub.add? (.on ns) = (if ns = [] ∨ ¬ns.Pairwise (· < ·) then none
        else some ⟨{ sub.topic with on := .items ns }, sub.rides⟩) ∧
      sub.add? (.ride ks) = (Rides.ofKinds? ks).map fun r => { sub with rides := r } := by
  refine ⟨?_, ?_, rfl⟩ <;> simp [Subscription.add?]

theorem Subscription.ofFlags?_eq (fs : List Flag) (f : Flag) :
    Subscription.ofFlags? [] = some {} ∧
      Subscription.ofFlags? (fs ++ [f]) = (Subscription.ofFlags? fs).bind (·.add? f) := by
  simp [Subscription.ofFlags?, List.foldlM_append]

theorem Subscription.canonical_iff (sub : Subscription) : sub.canonical = true ↔
    sub.topic.hears ≠ {} ∧ ∀ ns, sub.topic.on = .items ns → ns ≠ [] ∧ ns.Pairwise (· < ·) := by
  rcases sub with ⟨⟨hears, _ | ns⟩, rides⟩ <;> simp [Subscription.canonical]

theorem Topic.mem_overlap {app app' : String} {t t' : Topic} {k : Kind} :
    k ∈ Topic.overlap app app' t t' ↔ t.on.meets t'.on = true ∧ t.catchAll = false ∧
      t'.catchAll = false ∧ t.hears.has k = true ∧ t'.hears.has k = true ∧
      (app = app' ∨ k ≠ .agents ∧ k ≠ .peers) := by
  unfold Topic.overlap
  split <;> simp_all [Kind.mem_every, and_assoc]

theorem Topic.overlap_sublist (app app' : String) (t t' : Topic) :
    (Topic.overlap app app' t t').Sublist Kind.every := by
  unfold Topic.overlap
  split
  · exact List.filter_sublist
  · exact List.nil_sublist _

theorem Scope.meets_comm (s s' : Scope) : s.meets s' = s'.meets s := by
  rw [Bool.eq_iff_iff, Scope.meets_iff, Scope.meets_iff]
  constructor <;> rintro (h | h | ⟨ns, ms, p, h, h', hn, hm⟩)
  all_goals first
    | exact .inr (.inl h)
    | exact .inl h
    | exact .inr (.inr ⟨ms, ns, p, h', h, hm, hn⟩)

theorem Topic.overlap_comm (app app' : String) (t t' : Topic) :
    Topic.overlap app app' t t' = Topic.overlap app' app t' t := by
  simp only [Topic.overlap, Scope.meets_comm t.on t'.on, Bool.and_assoc, Bool.and_comm,
    Bool.and_left_comm, BEq.comm (a := app)]

theorem Subscription.defaults :
    ({} : Topic) = ⟨Kinds.everyButPeers, .repo⟩ ∧ ({} : Subscription) = ⟨{}, Rides.byDefault⟩ :=
  ⟨rfl, rfl⟩

def KindNamesReadBack : Prop :=
  ∀ k : Kind, k ∈ Kind.every ∧ Kind.ofName? k.name = some k

def ACatchAllHearsEveryKindButPeers : Prop :=
  ∀ t : Topic, t.catchAll = true → t.on = .repo ∧ ∀ k : Kind, k ≠ .peers → t.hears.has k = true

def OnlyChecksAlarmsAndOutsideRide : Prop :=
  ∀ (r : Rides) (k : Kind), r.has k = true →
    k = .passed ∨ k = .failed ∨ k = .outside ∨ k = .alarms

def TheTrailerFlagsReadBack : Prop :=
  ∀ sub : Subscription, sub.canonical = true → Subscription.ofFlags? sub.flags = some sub

theorem kindNamesReadBack : KindNamesReadBack := by
  intro k
  exact ⟨Kind.mem_every k, by cases k <;> decide +kernel⟩

theorem aCatchAllHearsEveryKindButPeers : ACatchAllHearsEveryKindButPeers :=
  fun t h => (Topic.catchAll_iff t).mp h

theorem onlyChecksAlarmsAndOutsideRide : OnlyChecksAlarmsAndOutsideRide := by
  intro r k h
  cases k <;> simp_all [Rides.has]

theorem theTrailerFlagsReadBack : TheTrailerFlagsReadBack := by
  rintro ⟨⟨hears, on⟩, rides⟩ hc
  have hne : hears ≠ {} := by
    intro e
    simp [Subscription.canonical, e] at hc
  have hi : hears.items.isEmpty = false := by
    cases e : hears.items with
    | nil => exact absurd e (Kinds.items_ne_nil hne)
    | cons _ _ => rfl
  have hk := Kinds.ofList_items hears
  have hr := Rides.ofKinds?_items rides
  cases on with
  | repo =>
    by_cases h1 : hears = Kinds.everyButPeers <;> by_cases h3 : rides = Rides.byDefault <;>
      simp [Subscription.ofFlags?, Subscription.flags, Subscription.add?, h1, h3, hi, hk, hr]
  | items ns =>
    have hns : ns.isEmpty = false ∧ ns.Pairwise (· < ·) := by
      simp only [Subscription.canonical, bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
        Bool.not_true, decide_eq_true_eq] at hc
      exact hc.2
    by_cases h1 : hears = Kinds.everyButPeers <;> by_cases h3 : rides = Rides.byDefault <;>
      simp [Subscription.ofFlags?, Subscription.flags, Subscription.add?, h1, h3, hi, hk, hr, hns]

namespace Fixture

theorem theDefaultIsACatchAll :
    ({} : Subscription).topic.catchAll = true ∧ ({} : Subscription).rides = { outside := true } ∧
      ({} : Subscription).flags = [] ∧ ({} : Subscription).topic.hears.has .peers = false ∧
      ({} : Subscription).rides.has .outside = true ∧
      ({} : Subscription).rides.items = [.outside] := by
  decide +kernel

theorem wordsAndPullsCannotRide :
    Rides.ofKinds? [.failed, .words] = none ∧ Rides.ofKinds? [.pulls] = none ∧
      Rides.ofKinds? [.agents] = none ∧ Rides.ofKinds? [.peers] = none := by
  decide +kernel

theorem rideNoneLetsNothingRide :
    (Subscription.ofFlags? [.ride []]).map (fun s => Kind.every.filter s.rides.has) = some [] ∧
      (({ rides := {} } : Subscription).flags = [.ride []]) ∧
      (Subscription.ofFlags? [.ride [.failed, .outside, .alarms]]).map (·.rides.items) =
        some [.failed, .outside, .alarms] := by
  decide +kernel

theorem aFailuresAgentsFlagsReadBack :
    ({ topic := { hears := { failed := true, alarms := true } } } : Subscription).flags =
        [.topics [.failed, .alarms]] ∧
      Subscription.ofFlags?
        ({ topic := { hears := { failed := true, alarms := true } } } : Subscription).flags =
      some { topic := { hears := { failed := true, alarms := true } } } := by
  decide +kernel

theorem aPrOwnersFlagsReadBack :
    ({ topic := { on := .items [512] } } : Subscription).flags = [.on [512]] ∧
      Subscription.ofFlags? [.on [512]] = some { topic := { on := .items [512] } } ∧
      Subscription.flags ⟨⟨{ failed := true }, .items [7]⟩, {}⟩ =
        [.topics [.failed], .on [7], .ride []] := by
  decide +kernel

theorem parsedFlagsAreCanonical :
    (Subscription.ofFlags? [.topics [.failed], .on [502, 571], .ride []]).map (·.canonical) =
        some true ∧
      Subscription.ofFlags? [.topics []] = none ∧ Subscription.ofFlags? [.on [571, 502]] = none ∧
      Subscription.ofFlags? [.on []] = none ∧ Subscription.ofFlags? [.on [502, 502]] = none ∧
      Subscription.ofFlags? [.ride [.pulls]] = none := by
  decide +kernel

theorem aWordsAgentAndAPrOwnerOverlapOnWords :
    Topic.overlap "claude" "claude" ⟨{ words := true }, .repo⟩ { on := .items [512] } = [.words] ∧
      Topic.overlap "claude" "claude" {} { hears := { words := true } } = [] ∧
      Topic.overlap "claude" "chatgpt-codex-connector" { hears := { words := true, agents := true } }
        { on := .items [512] } = [.words] ∧
      Topic.overlap "claude" "claude" { on := .items [512] } ⟨{ words := true }, .repo⟩ = [.words] ∧
      Topic.overlap "claude" "claude" { on := .items [7] } ⟨{ words := true }, .items [8]⟩ = [] ∧
      Topic.overlap "claude" "claude" { on := .items [7, 8] } ⟨{ words := true }, .items [8]⟩ =
        [.words] ∧
      Topic.overlap "claude" "claude" ⟨{ words := true }, .repo⟩ {} = [] ∧
      Topic.overlap "claude" "chatgpt-codex-connector" ⟨{ words := true, peers := true }, .repo⟩
        ⟨{ words := true, peers := true }, .items [7]⟩ = [.words] := by
  decide +kernel

theorem kindsAreEightWithDistinctNames :
    Kind.every.length = 8 ∧ (Kind.every.map Kind.name).Nodup ∧
      Kind.every.map Kind.name =
        ["words", "agents", "peers", "passed", "failed", "pulls", "outside", "alarms"] ∧
      Kind.ofName? "Words" = none ∧ Kind.ofName? "" = none := by
  decide +kernel

end Fixture

end MitosGate.Watch
